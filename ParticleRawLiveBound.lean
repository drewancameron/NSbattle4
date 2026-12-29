module

public import ParticleAdaptivePhysical

/-! # Completed live means and deterministic moving cuts on adaptive rows

Only labels between the current mass and the strict threshold can contribute
to the discrepancy. The bound keeps multiplicities and holds pathwise,
without any assumptions on the adaptive rule or on the noise stream.
-/

@[expose] public section
noncomputable section
open NestedSampling Set Real
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- A bound restricted to the rank strip suffices. When the two endpoints
coincide, the discrepancy can still contain every live label on that shell. -/
theorem live_record_cut_bound_strip (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, M.mass x ∈ uIcc a (S.currentMass n ω k) → |f x| ≤ B) :
    |S.liveMean n ω k f - S.recordMean n ω k (cutTest M a f)| ≤
      B * |1 - S.recordMean n ω k (cutTest M a (fun _ => 1))| := by
  let X := S.live n ω k
  let Y := fun j => S.deleted n ω (j+1)
  let g := cutTest M a f
  let h := cutTest M a (fun _ => 1)
  have one : S.liveMean n ω k (fun _ => 1) = 1 := by
    simp [liveMean, Label, div_self (by positivity : (n:ℝ)+2 ≠ 0)]
  have aux {ι : Type} (F G : ι → ℝ) (I : Finset ι) (hFG : ∀ j ∈ I, |F j| ≤ B * G j) :
      |(∑ j ∈ I, F j) / population n| ≤ B * |(∑ j ∈ I, G j) / population n| := by
    rw [abs_div, abs_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum hFG).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hB
  rw [S.recordMean_eq_liveMean_add_deleted, S.recordMean_eq_liveMean_add_deleted]
  by_cases hq : S.currentMass n ω k < a
  · have hpass (l : Point d → ℝ) :
        S.liveMean n ω k (cutTest M a l) = S.liveMean n ω k l := by
      unfold liveMean
      exact congrArg (· / ((n:ℝ)+2)) (Finset.sum_congr rfl fun i _ =>
        ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt hq))
    rw [hpass, hpass, one, sub_add_cancel_left, sub_add_cancel_left, abs_neg, abs_neg]
    apply aux (fun j => g (Y j)) (fun j => h (Y j)) (Finset.range k)
    intro j hj
    by_cases h' : M.mass (Y j) < a
    · have hlow : S.currentMass n ω k ≤ M.mass (Y j) :=
        (S.antitone_currentMass n ω (Finset.mem_range.mp hj).le).trans_eq
          (S.mass_deleted_succ n ω j).symm
      simpa [g,h,cutTest,h'] using hb (Y j) (by rw [uIcc_of_ge hq.le]; exact ⟨hlow,h'.le⟩)
    · simp [g,h,cutTest,h']
  · have hfail (l : Point d → ℝ) :
        (∑ j ∈ Finset.range k, cutTest M a l (S.deleted n ω (j+1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
      exact ((le_of_not_gt hq).trans ((S.antitone_currentMass n ω (Finset.mem_range.mp hj).le).trans_eq
        (S.mass_deleted_succ n ω j).symm)).not_gt
    rw [hfail, hfail, zero_div, add_zero, add_zero]
    nth_rw 1 [← one]
    unfold liveMean
    rw [← sub_div, ← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply aux (fun i => f (X i) - g (X i)) (fun i => 1 - h (X i)) Finset.univ
    intro i _
    by_cases h' : M.mass (X i) < a
    · simp [g,h,cutTest,h']
    · simpa [g,h,cutTest,h'] using hb (X i) (by
        rw [uIcc_of_le (le_of_not_gt hq)]
        exact ⟨le_of_not_gt h',S.mass_live_le_currentMass n ω k i⟩)

/-- At completed events the live and strict historical multisets are nested. -/
theorem live_record_cut_bound (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |S.liveMean n ω k f - S.recordMean n ω k (cutTest M a f)| ≤
      B * |1 - S.recordMean n ω k (cutTest M a (fun _ => 1))| :=
  S.live_record_cut_bound_strip n ω k a ((abs_nonneg _).trans (hb 0)) (fun x _ => hb x)

/-- Cost of the fractional birth at the observation time. -/
theorem abs_recordMean_sub_recordAt_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |S.recordMean n ω (completed n t) f - S.recordAt n ω t f| ≤ B / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hθ : 0 ≤ population n * t - completed n t :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ' : population n * t - completed n t < 1 := Nat.self_sub_floor_lt_one _
  simp only [recordAt]
  split
  · rw [sub_self,abs_zero]
    positivity
  · rw [sub_add_cancel_left,abs_neg,abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg hθ]
    exact div_le_div_of_nonneg_right ((mul_le_mul hθ'.le (hb _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) hN.le

/-- The strip bound controls the completed discrepancy. Only the fractional
birth needs the mark's global bound. -/
theorem live_sub_centeredRecord_le_strip (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} {B C : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, M.mass x ∈ uIcc (r t) (S.currentMass n ω (completed n t)) → |f x| ≤ B)
    (hc : ∀ x, |f x| ≤ C) :
    |sqrt (population n) * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f) -
      S.centeredRecord n ω t (cutTest M (r t) f)| ≤
      B * |S.unitCutValue n ω t| + (B+C) / sqrt (population n) := by
  let k := completed n t
  let g := cutTest M (r t) f
  let h := cutTest M (r t) (fun _ => 1)
  have hN : 0 < population n := by unfold population; positivity
  have hC := (abs_nonneg _).trans (hc 0)
  have hg (x) : |g x| ≤ C := by unfold g cutTest; split <;> simp [hc,hC]
  have hh (x) : |h x| ≤ 1 := by unfold h cutTest; split <;> simp
  have hcount : |1 - S.recordMean n ω k h| ≤
      |S.recordAt n ω t h - 1| + 1 / population n := by
    rw [abs_sub_comm 1]
    exact (abs_sub_le _ (S.recordAt n ω t h) _).trans
      ((add_le_add (S.abs_recordMean_sub_recordAt_le n ω ht hh) le_rfl).trans_eq (add_comm ..))
  have hd := (abs_sub_le (S.liveMean n ω k f) (S.recordMean n ω k g)
      (S.recordAt n ω t g)).trans
    (add_le_add ((S.live_record_cut_bound_strip n ω k (r t) hB hb).trans
      (mul_le_mul_of_nonneg_left hcount hB)) (S.abs_recordMean_sub_recordAt_le n ω ht hg))
  rw [centeredRecord,fluidRecordMean_cutTest,← mul_sub,sub_sub_sub_cancel_right,
    S.unitCutValue_eq n ω ht,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hd (sqrt_nonneg _)).trans_eq ?_
  have he : sqrt (population n) / population n = 1 / sqrt (population n) := by
    rw [div_eq_div_iff hN.ne' (sqrt_pos.mpr hN).ne',mul_self_sqrt hN.le,one_mul]
  change sqrt (population n) * (B * (|S.recordAt n ω t h - 1| + 1 / population n) +
      C / population n) = B * (sqrt (population n) * |S.recordAt n ω t h - 1|) +
      (B+C) / sqrt (population n)
  rw [show (B+C) / sqrt (population n) = (B+C) * (sqrt (population n) / population n) by
    rw [he,mul_one_div]]
  ring

/-- Comparison against the marked moving cut at the actual observation time. -/
theorem live_sub_centeredRecord_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |sqrt (population n) * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f) -
      S.centeredRecord n ω t (cutTest M (r t) f)| ≤
      B * |S.unitCutValue n ω t| + 2*B / sqrt (population n) := by
  rw [two_mul]
  exact S.live_sub_centeredRecord_le_strip n ω ht ((abs_nonneg _).trans (hb 0))
    (fun x _ => hb x) hb

/-- Only two deterministic moving cuts are needed for the live fluctuation. -/
theorem live_le_moving_cuts (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |sqrt (population n) * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f)| ≤
      |S.centeredRecord n ω t (cutTest M (r t) f)| +
      B * |S.unitCutValue n ω t| + 2*B / sqrt (population n) := by
  rw [add_assoc,add_comm]
  exact (abs_sub_abs_le_abs_sub _ _).trans (S.live_sub_centeredRecord_le n ω ht hb)
    |> sub_le_iff_le_add.mp

end ParticleReview.AdaptiveRule
