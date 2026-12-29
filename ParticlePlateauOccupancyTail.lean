module

public import ParticlePlateauOccupancy
public import ParticleTargetHit

/-! # Loss of a state after the cutoff passes its bin

For a bin strictly above the terminal fluid cutoff, the probability of
any rank at or above the bin from the terminal index onward is O(N^(-p/2))
for each positive integer p. At the left edge, absence is compared with
strict clearance at the horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U)) (T : Fin M.T → w.Transition)

/-- Any fixed cutoff with slack at H is cleared for good, except on an
event whose probability decays faster than every fixed inverse power. -/
theorem late_rank_bound
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    {H a : ℝ} (ha : r H < a) (ha1 : a ≤ 1) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ k ≥ completed n H, ∃ j, a ≤ w.rank (P.targetLive n ζ k j)} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨S',Q,he,hQ,hrev,_⟩ := w.exists_presentation M T
  have ha0 : 0 < a := (Real.exp_pos _).trans ha
  let B := -Real.log a
  have hB : 0 ≤ B := neg_nonneg.mpr (Real.log_nonpos ha0.le ha1)
  have hH : B < H := neg_lt.mpr ((Real.lt_log_iff_exp_lt ha0).mpr ha)
  have hr : r B = a := by rw [r, show B = -Real.log a from rfl, neg_neg, Real.exp_log ha0]
  obtain ⟨C,hC,hbound⟩ := Q.target_simultaneous_failure_bound hrev hB hH p hp
  refine ⟨C,hC,fun n => ?_⟩
  let D : Set (RankPresentation.Sequence (Fin m × U) n) :=
    {x | ∃ j, a ≤ w.rank ((x (completed n H)).1 j)}
  have hD : MeasurableSet D := by
    simp only [D, ofPred_exists]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      (w.measurable_rank.comp ((measurable_pi_apply j).comp (measurable_pi_apply _).fst))
  have hmap : (P.targetLaw n).real (P.targetSequence n ⁻¹' D) =
      (Q.targetLaw n).real (Q.targetSequence n ⁻¹' D) := by
    rw [Measure.real, ← Measure.map_apply (P.measurable_targetSequence n) hD,
      P.targetSequence_law_of_realizes Q h hQ, Measure.map_apply (Q.measurable_targetSequence n) hD]
    rfl
  refine le_trans (measureReal_mono ?_) (hmap.trans_le (le_trans (measureReal_mono ?_) (hbound n)))
  · rintro ζ ⟨k,hk,j,hj⟩
    rw [← w.mass_eq_rank_of_realizes P T h] at hj
    have hx : a ≤ P.targetCurrentMass n ζ k :=
      hj.trans (Finset.le_sup' (fun i => P.mass (P.targetLive n ζ k i)) (Finset.mem_univ j))
    obtain ⟨l,_,hl⟩ := (Finset.le_sup'_iff _).mp
      (hx.trans (P.antitone_targetCurrentMass n ζ hk))
    exact ⟨l,by rw [w.mass_eq_rank_of_realizes P T h] at hl; exact hl⟩
  · rintro ζ ⟨j,hj⟩
    refine ⟨B,⟨hB,le_rfl⟩,?_⟩
    rw [RankPresentation.targetHitSuccess, decide_eq_false_iff_not, not_lt, hr,
      RankPresentation.targetCurrentMass, w.mass_eq_rank he]
    exact hj.trans (Finset.le_sup' (fun i => w.rank (Q.targetLive n ζ (completed n H) i))
      (Finset.mem_univ j))

/-- Once the fluid cutoff is strictly below the left edge, presence of
this state or any later one is exceptionally unlikely. -/
theorem state_survival_bound
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) {H : ℝ} (hlate : r H < w.left i) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ k ≥ completed n H, ∃ j, i ≤ (P.targetLive n ζ k j).1} ≤
        C / Real.sqrt (population n)^p := by
  have hle := (le_add_of_nonneg_right (w.pos i).le).trans (w.right_le_one i)
  obtain ⟨C,hC,hbound⟩ := w.late_rank_bound P T h hlate hle p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (hbound n)⟩
  rintro ζ ⟨k,hk,j,hj⟩
  exact ⟨k,hk,j,not_lt.mp fun hlt => hj.not_gt ((w.rank_lt_left_iff _ i).mp hlt)⟩

/-- At equality, in the absence of later states, a strict clearance exactly
at the cap already counts as success and excludes the boundary state. -/
theorem state_empty_iff_clearance (hmass : P.mass = w.rank)
    (i : Fin m) {H : ℝ} (hedge : r H = w.left i) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M (Fin m × U) n)
    (hle : ∀ j, (P.targetLive n ζ (completed n H) j).1 ≤ i) :
    (∀ j, (P.targetLive n ζ (completed n H) j).1 ≠ i) ↔
      P.targetHitSuccess H H n ζ = true := by
  simp only [RankPresentation.targetHitSuccess, decide_eq_true_iff,
    RankPresentation.targetCurrentMass, hmass, hedge, Finset.sup'_lt_iff,
    Finset.mem_univ, forall_const, w.rank_lt_left_iff]
  exact ⟨fun h j => lt_of_le_of_ne (hle j) (h j), fun h j => (h j).ne⟩

/-- At the edge, the two events agree outside a set of probability
O(N^(-p/2)). The limiting probability is given by `state_edge_limit`. -/
theorem state_edge_disagreement_bound
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (i : Fin m) {H : ℝ} (hedge : r H = w.left i) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ¬ ((∀ j, (P.targetLive n ζ (completed n H) j).1 ≠ i) ↔
        P.targetHitSuccess H H n ζ = true)} ≤ C / Real.sqrt (population n)^p := by
  have ha : r H < w.left i + w.p i := hedge.trans_lt (lt_add_of_pos_right _ (w.pos i))
  obtain ⟨C,hC,hbound⟩ := w.late_rank_bound P T h ha (w.right_le_one i) p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (hbound n)⟩
  intro ζ hζ
  by_contra hnone
  apply hζ
  apply w.state_empty_iff_clearance P (w.mass_eq_rank_of_realizes P T h) i hedge n ζ
  intro j
  by_contra! hj
  exact hnone ⟨_,le_rfl,j,(w.right_le_left hj).trans (w.rank_bin _).1⟩

end ParticleReview.Plateau.Weights
