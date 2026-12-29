module

public import ParticlePlateauCritical
public import ParticlePlateauInitial
public import ParticlePlateauPayoffTotal

/-! # A finite state can disappear only once

A label in a bin survives until the maximum rank enters that bin.
If the last such label disappears, the maximum falls strictly below the
left edge. This holds pathwise, including ties and copied births. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d n : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U))
  (T : Fin M.T → w.Transition) (i : Fin m) (ζ : RankPresentation.TargetNoise M (Fin m × U) n)

/-- Absence after an observed presence implies strict clearance. -/
theorem state_loss_clears (hm : P.mass = w.rank) {l k : ℕ} (hlk : l ≤ k)
    (hl : ∃ j, (P.targetLive n ζ l j).1 = i)
    (hk : ∀ j, (P.targetLive n ζ k j).1 ≠ i) :
    P.targetCurrentMass n ζ k < w.left i := by
  induction hlk with
  | refl =>
    obtain ⟨j,hj⟩ := hl
    exact (hk j hj).elim
  | @step k hle ih =>
    have hmono := P.antitone_targetCurrentMass n ζ (Nat.le_succ k)
    by_cases he : ∀ j, (P.targetLive n ζ k j).1 ≠ i
    · exact hmono.trans_lt (ih he)
    push Not at he
    obtain ⟨j,hj⟩ := he
    have hv : j = P.victim (P.targetLive n ζ k) (ζ.2 k).1 := by
      by_contra hne
      apply hk j
      simpa only [RankPresentation.targetLive, Function.update_of_ne hne] using hj
    have hu : P.targetCurrentMass n ζ (k+1) < w.left i + w.p i := by
      refine hmono.trans_lt ?_
      rw [← P.mass_targetDeleted_succ, hm]
      have hd : (P.targetDeleted n ζ (k+1)).1 = i := by rw [hv] at hj; exact hj
      simpa only [hd] using (w.rank_bin (P.targetDeleted n ζ (k+1))).2
    rw [RankPresentation.targetCurrentMass, hm, Finset.sup'_lt_iff] at hu ⊢
    intro s hs
    apply (w.rank_lt_left_iff _ i).2
    apply lt_of_le_of_ne _ (hk s)
    by_contra! hgt
    exact (hu s hs).not_ge ((w.right_le_left hgt).trans (w.rank_bin _).1)

/-- Once lost after presence, the state is absent at every later index. -/
theorem state_loss_permanent (hm : P.mass = w.rank) {l k : ℕ} (hlk : l ≤ k)
    (hl : ∃ j, (P.targetLive n ζ l j).1 = i)
    (hk : ∀ j, (P.targetLive n ζ k j).1 ≠ i) :
    ∀ u ≥ k, ∀ j, (P.targetLive n ζ u j).1 < i := by
  intro u hu
  have h := (P.antitone_targetCurrentMass n ζ hu).trans_lt
    (w.state_loss_clears P i ζ hm hlk hl hk)
  simpa only [RankPresentation.targetCurrentMass, hm, Finset.sup'_lt_iff, Finset.mem_univ,
    forall_const, w.rank_lt_left_iff] using h

/-- Even if the bin starts empty and is later discovered, any absence
in a closed interval is witnessed by one of its endpoints. -/
theorem state_empty_iff_endpoints (hm : P.mass = w.rank) {l k : ℕ} (hlk : l ≤ k) :
    (∃ s ∈ Icc l k, ∀ j, (P.targetLive n ζ s j).1 ≠ i) ↔
    (∀ j, (P.targetLive n ζ l j).1 ≠ i) ∨ (∀ j, (P.targetLive n ζ k j).1 ≠ i) := by
  constructor
  · rintro ⟨s,⟨hls,hsk⟩,hs⟩
    by_cases hl : ∀ j, (P.targetLive n ζ l j).1 ≠ i
    · exact Or.inl hl
    push Not at hl
    exact Or.inr fun j => (w.state_loss_permanent P i ζ hm hls hl hs k hsk j).ne
  · rintro (hl|hk)
    · exact ⟨l,left_mem_Icc.mpr hlk,hl⟩
    · exact ⟨k,right_mem_Icc.mpr hlk,hk⟩


/-- At the critical horizon, the probability of absence at any completed
index, including initialization, tends to one half. The extra event over
terminal absence costs at most the initial miss probability. -/
theorem state_edge_ever_limit
    (h : P.Realizes w.prior w.comparison (fun t => (T t).kernel)) (i : Fin m) {H : ℝ}
    (hedge : r H = w.left i) :
    Tendsto (fun n => (P.targetLaw n).real
      {ζ | ∃ s ≤ completed n H, ∀ j, (P.targetLive n ζ s j).1 ≠ i}) atTop (𝓝 (1 / 2)) := by
  have ht := w.state_edge_limit P T h i hedge
  have hp : w.p i ≤ 1 := (le_add_of_nonneg_left (w.left_nonneg i)).trans (w.right_le_one i)
  have h0 : Tendsto (fun n => (P.targetLaw n).real {ζ | ∀ j, (ζ.1 j).1 ≠ i})
      atTop (𝓝 0) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp)
      (sub_lt_self 1 (w.pos i))).comp (tendsto_add_atTop_nat 2)
    apply hz.congr
    intro n
    simpa only [Function.comp_apply, Finset.mem_singleton, Finset.sum_singleton] using
      (w.initial_absence_exact P h.1 {i} n).symm
  have hu := h0.add ht
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu ?_ ?_
  · exact fun n => measureReal_mono fun ζ hζ => ⟨_,le_rfl,hζ⟩
  · intro n
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    rintro ζ ⟨s,hs,he⟩
    exact (w.state_empty_iff_endpoints P i ζ (w.mass_eq_rank_of_realizes P T h)
      (Nat.zero_le (completed n H))).mp ⟨s,⟨Nat.zero_le _,hs⟩,he⟩

end ParticleReview.Plateau.Weights
