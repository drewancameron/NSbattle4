module

public import CutoffCell

/-! # Physical cutoff-cell estimates for iterated Metropolis attempts -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace NestedSampling

variable {d : ℕ}

private theorem integrable_payoff_at_seed (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (x : Point d) :
    Integrable (fun e => attemptPayoff M a f (x, e)) M.proposal :=
  .of_bound ((measurable_attemptPayoff M a hf).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
    (ae_of_all _ fun e => abs_attemptPayoff_le M a hC (x,e))

private theorem abs_attemptTest_sub_le_mul (M : Model d) (a : ℝ) {f g A : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hA : Measurable A) {C B D : ℝ}
    (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |g y| ≤ C) (hB : ∀ y, |A y| ≤ B)
    (hfg : ∀ y, |f y - g y| ≤ D * A y) (x : Point d) :
    |attemptTest M a f x - attemptTest M a g x| ≤ D * attemptTest M a A x := by
  have hfI := integrable_payoff_at_seed M a hf hC x
  have hgI := integrable_payoff_at_seed M a hg hC' x
  have hAI := integrable_payoff_at_seed M a hA hB x
  simp only [attemptTest_eq_integral]
  rw [← integral_sub hfI hgI, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hfI.sub hgI).abs) (hAI.const_mul D)
  intro e
  let α := massAcceptance M a x (x + e)
  have hα : α ∈ Icc 0 1 := massAcceptance_mem_Icc ..
  change |(α * f (x + e) + (1 - α) * f x) - (α * g (x + e) + (1 - α) * g x)| ≤
    D * (α * A (x + e) + (1 - α) * A x)
  calc
    _ = |α * (f (x + e) - g (x + e)) + (1 - α) * (f x - g x)| := by
      congr 1
      ring
    _ ≤ α * |f (x + e) - g (x + e)| + (1 - α) * |f x - g x| := by
      simpa only [abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)] using
        abs_add_le (α * (f (x+e) - g (x+e))) ((1-α) * (f x - g x))
    _ ≤ α * (D * A (x+e)) + (1 - α) * (D * A x) := add_le_add
      (mul_le_mul_of_nonneg_left (hfg _) hα.1)
      (mul_le_mul_of_nonneg_left (hfg _) (sub_nonneg.mpr hα.2))
    _ = _ := by ring

private theorem abs_iterate_attemptTest_sub_le_mul (M : Model d) (a : ℝ)
    {f g A : Point d → ℝ} (hf : Measurable f) (hg : Measurable g) (hA : Measurable A)
    {C B D : ℝ} (hC : ∀ y, |f y| ≤ C) (hC' : ∀ y, |g y| ≤ C) (hB : ∀ y, |A y| ≤ B)
    (hfg : ∀ y, |f y - g y| ≤ D * A y) (k : ℕ) (x : Point d) :
    |((attemptTest M a)^[k] f) x - ((attemptTest M a)^[k] g) x| ≤
      D * ((attemptTest M a)^[k] A) x := by
  induction k generalizing x with
  | zero => exact hfg x
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact abs_attemptTest_sub_le_mul M a (measurable_iterate_attemptTest M a k hf)
      (measurable_iterate_attemptTest M a k hg) (measurable_iterate_attemptTest M a k hA)
      (abs_iterate_attemptTest_le M a k hC) (abs_iterate_attemptTest_le M a k hC')
      (abs_iterate_attemptTest_le M a k hB) ih x

/-- A uniform one-attempt bound on bounded Borel tests telescopes for all seeds.
Each preceding attempt is dominated by the same positive, cutoff-independent envelope. -/
theorem abs_iterate_attemptTest_sub_le_sum_envelope (M : Model d) {a b : ℝ}
    {A : Point d → ℝ} (hA : Measurable A) (hA0 : 0 ≤ A) {B : ℝ} (hB : ∀ y, |A y| ≤ B)
    {C : ℝ} (hone : ∀ {g : Point d → ℝ}, Measurable g → (∀ y, |g y| ≤ C) →
      ∀ x, |attemptTest M a g x - attemptTest M b g x| ≤ 2 * C * A x)
    (k : ℕ) {f : Point d → ℝ} (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) (x : Point d) :
    |((attemptTest M a)^[k] f) x - ((attemptTest M b)^[k] f) x| ≤
      2 * C * ∑ i ∈ Finset.range k, ((attemptEnvelope M)^[i] A) x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have hK := abs_iterate_attemptTest_sub_le_mul M a (measurable_attemptTest M a hf)
      (measurable_attemptTest M b hf) hA (abs_attemptTest_le M a hC) (abs_attemptTest_le M b hC)
      hB (hone hf hC) k x
    have hD : 0 ≤ 2 * C := mul_nonneg (by norm_num) ((abs_nonneg _).trans (hC x))
    have hE := mul_le_mul_of_nonneg_left (iterate_attemptTest_le_envelope M a k hA hA0 hB x) hD
    have hprev := ih (measurable_attemptTest M b hf) (abs_attemptTest_le M b hC)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Finset.sum_range_succ, mul_add]
    exact (abs_sub_le _ (((attemptTest M a)^[k] (attemptTest M b f)) x) _).trans
      ((add_le_add (hK.trans hE) hprev).trans_eq (add_comm ..))

/-- The G3.17 pointwise bound for any number of physical attempts, including zero.
Both thresholds range over the same closed cell, while proposals use the strict cutoff. -/
theorem abs_iterate_attemptTest_sub_le_massCellSum (M : Model d) (k : ℕ) {l u a b : ℝ}
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (x : Point d) :
    |((attemptTest M a)^[k] f) x - ((attemptTest M b)^[k] f) x| ≤
      2 * C * ∑ i ∈ Finset.range k, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x := by
  obtain ⟨hA, hA01⟩ := massCellAcceptance_properties M l u
  exact abs_iterate_attemptTest_sub_le_sum_envelope M hA (fun y => (hA01 y).1)
    (fun y => (abs_of_nonneg (hA01 y).1).trans_le (hA01 y).2)
    (fun hg hC' => abs_attemptTest_sub_le_massCellAcceptance M ha hb hg hC') k hf hC x

/-- G3.17 for the complete replacement, at every physical seed and for any two cutoffs
in the same parameter cell. -/
theorem abs_replacementTest_sub_le_massCellSum (M : Model d) {l u a b : ℝ}
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ y, |f y| ≤ C) (x : Point d) :
    |replacementTest M a f x - replacementTest M b f x| ≤
      2 * C * ∑ i ∈ Finset.range M.T, ((attemptEnvelope M)^[i] (massCellAcceptance M l u)) x :=
  abs_iterate_attemptTest_sub_le_massCellSum M M.T ha hb hf hC x

end NestedSampling
