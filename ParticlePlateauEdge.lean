module

public import ParticlePlateauOccupancyTail

/-! # Terminal absence at a bin edge

At the boundary use the completed grid index itself. The extra unit of
horizon separates the fallback of the capped time from that index. The
clearance probability transfers across realizations, and the vanishing
disagreement bound transfers its limit to the state event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : RankPresentation S E)

/-- Strict clearance through floor(NH) includes success exactly at that
index. With cap H+1 the fallback lies strictly beyond floor(NH). -/
theorem targetHitSuccess_iff_time_le {H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    (ζ : TargetNoise M E n) :
    P.targetHitSuccess H H n ζ = true ↔
      (P.targetHit (H+1) H n ζ : ℝ) / population n ≤ H := by
  have hN : 0 < population n := by unfold population; positivity
  have hprod := mul_nonneg hN.le hH
  have hk : completed n H < completed n (H+1) := by
    rw [completed, completed, ← Nat.add_one_le_iff, ← Nat.floor_add_one hprod]
    apply Nat.floor_mono
    rw [mul_add, mul_one]
    exact add_le_add_right (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]) _
  rw [div_le_iff₀ hN, mul_comm H, ← Nat.le_floor_iff hprod]
  change P.targetHitSuccess H H n ζ = true ↔ P.targetHit (H+1) H n ζ ≤ completed n H
  rw [targetHitSuccess, decide_eq_true_iff, ← not_lt, P.lt_targetHit_iff, and_iff_right hk, not_le]

end NestedSampling.RankPresentation

namespace ParticleReview.Plateau.Weights
variable {m d : ℕ} {M : Model d} {S S' : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U)) (P' : RankPresentation S' (Fin m × U))
  (T : Fin M.T → w.Transition)

/-- The terminal strict clearance event has the same probability for all
implementations, even if the underlying smooth schedules differ. -/
theorem clearance_probability_eq
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (h' : P'.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (H : ℝ) (n : ℕ) :
    (P.targetLaw n).real {ζ | P.targetHitSuccess H H n ζ = true} =
      (P'.targetLaw n).real {ζ | P'.targetHitSuccess H H n ζ = true} := by
  let A : Set (RankPresentation.Sequence (Fin m × U) n) :=
    {x | ∀ j, w.rank ((x (completed n H)).1 j) < r H}
  have hA : MeasurableSet A := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt
      (w.measurable_rank.comp ((measurable_pi_apply j).comp (measurable_pi_apply _).fst))
      measurable_const
  have he (S : RefreshSchedule M) (Q : RankPresentation S (Fin m × U)) (hm : Q.mass = w.rank) :
      {ζ | Q.targetHitSuccess H H n ζ = true} = Q.targetSequence n ⁻¹' A := by
    ext ζ
    simp only [mem_ofPred_eq, RankPresentation.targetHitSuccess, decide_eq_true_iff,
      RankPresentation.targetCurrentMass, Finset.sup'_lt_iff, Finset.mem_univ, forall_const,
      hm, mem_preimage, A, RankPresentation.targetSequence]
  rw [he S P (w.mass_eq_rank_of_realizes P T h), he S' P' (w.mass_eq_rank_of_realizes P' T h'),
    Measure.real, Measure.real, ← Measure.map_apply (P.measurable_targetSequence n) hA,
    P.targetSequence_law_of_realizes P' h h', Measure.map_apply (P'.measurable_targetSequence n) hA]

/-- At an exact left edge the terminal absence probability inherits the
half-probability limit of strict clearance. For absence at any completed
index through the horizon see `state_edge_ever_limit`. -/
theorem state_edge_limit_of_clearance
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) {H : ℝ} (hedge : r H = w.left i)
    (hclear : Tendsto (fun n => (P.targetLaw n).real {ζ | P.targetHitSuccess H H n ζ = true})
      atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => (P.targetLaw n).real
      {ζ | ∀ j, (P.targetLive n ζ (completed n H) j).1 ≠ i}) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C,_,hbound⟩ := w.state_edge_disagreement_bound P T h i hedge 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n => C / Real.sqrt (population n)^1) atTop (𝓝 0) := by
    simpa only [pow_one, Function.comp_def] using
      (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C
  have hupper := hclear.add hsmall
  rw [add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hclear hupper ?_ ?_
  · intro n
    refine measureReal_mono ?_
    intro ζ hs j
    have he : P.targetHitSuccess H H n ζ = true := hs
    rw [RankPresentation.targetHitSuccess, decide_eq_true_iff,
      RankPresentation.targetCurrentMass, Finset.sup'_lt_iff,
      w.mass_eq_rank_of_realizes P T h, hedge] at he
    exact ((w.rank_lt_left_iff _ i).mp (he j (Finset.mem_univ j))).ne
  · intro n
    refine le_trans (measureReal_mono ?_)
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (hbound n)))
    intro ζ hs
    by_cases hζ : P.targetHitSuccess H H n ζ = true
    · exact Or.inl hζ
    · exact Or.inr fun he => hζ (he.mp hs)

end ParticleReview.Plateau.Weights
