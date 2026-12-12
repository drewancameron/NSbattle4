module

public import WordApproximation
public import KernelComparison
public import SimplexL2
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! # G3.26 contractions for strict cut and physical inflow letters -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

private theorem integrable_wordPayoff (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x : Point d) :
    Integrable (fun e => attemptPayoff M a f (x,e)) M.proposal :=
  .of_bound ((measurable_attemptPayoff M a hf).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
    (ae_of_all _ fun e => abs_attemptPayoff_le M a hB (x,e))

private theorem iterate_attemptTest_sub (M : Model d) (a : ℝ) (k : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    (attemptTest M a)^[k] (fun x => f x - g x) =
      fun x => ((attemptTest M a)^[k] f) x - ((attemptTest M a)^[k] g) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih]
    funext x
    simp only [attemptTest_eq_integral]
    rw [← integral_sub
      (integrable_wordPayoff M a (measurable_iterate_attemptTest M a k hf) (abs_iterate_attemptTest_le M a k hB) x)
      (integrable_wordPayoff M a (measurable_iterate_attemptTest M a k hg) (abs_iterate_attemptTest_le M a k hC) x)]
    exact integral_congr_ae (ae_of_all _ fun e => by dsimp [attemptPayoff]; ring)

/-- Acting on a bracket width is the difference of the two acted-on endpoints. -/
theorem wordOp_sub (M : Model d) (op : WordOp) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    wordTest M (fun x => f x - g x) [op] =
      fun x => wordTest M f [op] x - wordTest M g [op] x := by
  funext x
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [wordTest, cutTest, h]
  | inflow a =>
    by_cases h : M.mass x < a <;>
      simp [wordTest, cutTest, replacementTest, h, iterate_attemptTest_sub M a M.T hf hg hB hC]

/-- Both physical letters preserve pointwise order at every seed. -/
theorem wordOp_mono (M : Model d) (op : WordOp) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) (hfg : f ≤ g) :
    wordTest M f [op] ≤ wordTest M g [op] := by
  have ih (a : ℝ) (k : ℕ) : (attemptTest M a)^[k] f ≤ (attemptTest M a)^[k] g := by
    induction k with
    | zero => exact hfg
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact attemptTest_mono M a (measurable_iterate_attemptTest M a k hf)
        (measurable_iterate_attemptTest M a k hg) (abs_iterate_attemptTest_le M a k hB)
        (abs_iterate_attemptTest_le M a k hC) ih
  intro x
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [wordTest, cutTest, h, hfg x]
  | inflow a => by_cases h : M.mass x < a <;> simp [wordTest, cutTest, replacementTest, h, ih a M.T x]

/-- The common outer cutoff of either physical word letter. -/
def WordOp.cutoff : WordOp → Icc (0 : ℝ) 1
  | .cut a | .inflow a => a

/-- Restricted prior stationarity for either word letter, including cutoff zero and one. -/
theorem integral_wordOp_eq_restrict (M : Model d) (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, wordTest M f [op] x ∂M.prior) = ∫ x in {x | M.mass x < op.cutoff}, f x ∂M.prior := by
  have hcut (a : ℝ) (g : Point d → ℝ) :
      (∫ x, cutTest M a g x ∂M.prior) = ∫ x in {x | M.mass x < a}, g x ∂M.prior :=
    integral_indicator (measurableSet_lt M.measurable_mass measurable_const)
  cases op with
  | cut a => exact hcut a f
  | inflow a => exact (hcut a _).trans (integral_replacementTest_restrict M a hf hB)

private theorem jensen_attempt (M : Model d) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hc : Continuous φ) {D : ℝ} (hD : ∀ t, |t| ≤ B → |φ t| ≤ D) (x : Point d) :
    φ (attemptTest M a f x) ≤ attemptTest M a (fun y => φ (f y)) x := by
  let p := fun e => attemptPayoff M a f (x,e)
  have hp : Measurable p := (measurable_attemptPayoff M a hf).comp
    (measurable_const.prodMk measurable_id)
  have hI : Integrable (φ ∘ p) M.proposal := .of_bound (hc.measurable.comp hp).aestronglyMeasurable D
    (ae_of_all _ fun e => hD _ (abs_attemptPayoff_le M a hB (x,e)))
  simp only [attemptTest_eq_integral]
  apply (hφ.map_integral_le hc.continuousOn isClosed_univ (ae_of_all _ (fun e => mem_univ (p e)))
    (integrable_wordPayoff M a hf hB x) hI).trans
  apply integral_mono hI (integrable_wordPayoff M a (hc.measurable.comp hf) (fun y => hD _ (hB y)) x)
  intro e
  have h := massAcceptance_mem_Icc M a x (x+e)
  exact hφ.2 (mem_univ (f (x+e))) (mem_univ (f x)) h.1 (sub_nonneg.mpr h.2) (by ring)

/-- Jensen's inequality at every physical seed, including the cemetery value supplied
by the outer strict cut. The convex test fixes zero at this cut. -/
theorem wordOp_jensen (M : Model d) (op : WordOp) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
    (hc : Continuous φ) (h0 : φ 0 = 0) {D : ℝ} (hD : ∀ t, |t| ≤ B → |φ t| ≤ D)
    (x : Point d) : φ (wordTest M f [op] x) ≤ wordTest M (fun y => φ (f y)) [op] x := by
  have ih (a : ℝ) (k : ℕ) : ∀ z, φ (((attemptTest M a)^[k] f) z) ≤
      ((attemptTest M a)^[k] (fun y => φ (f y))) z := by
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih =>
      have hm := measurable_iterate_attemptTest M a k hf
      have hb := abs_iterate_attemptTest_le M a k hB
      intro z
      simp only [Function.iterate_succ_apply']
      exact (jensen_attempt M a hm hb hφ hc hD z).trans
        (attemptTest_mono M a (hc.measurable.comp hm)
          (measurable_iterate_attemptTest M a k (hc.measurable.comp hf))
          (fun y => hD _ (hb y)) (abs_iterate_attemptTest_le M a k (fun y => hD _ (hB y))) ih z)
  cases op with
  | cut a => by_cases h : M.mass x < a <;> simp [wordTest, cutTest, h, h0]
  | inflow a => by_cases h : M.mass x < a <;> simp [wordTest, cutTest, replacementTest, h, h0, ih a M.T x]

private theorem integral_wordOp_convex_le (M : Model d) (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hc : Continuous φ) (h0 : φ 0 = 0) (hn : ∀ t, 0 ≤ φ t)
    {D : ℝ} (hD : ∀ t, |t| ≤ B → |φ t| ≤ D) :
    (∫ x, φ (wordTest M f [op] x) ∂M.prior) ≤ ∫ x, φ (f x) ∂M.prior := by
  have hF := wordTest_measurable_bound M hf hB [op]
  have hGm := hc.measurable.comp hf
  have hGb (y : Point d) := hD _ (hB y)
  have hG := wordTest_measurable_bound M hGm hGb [op]
  calc
    _ ≤ ∫ x, wordTest M (fun y => φ (f y)) [op] x ∂M.prior := integral_mono
      (.of_bound (hc.measurable.comp hF.1).aestronglyMeasurable D (ae_of_all _ fun x => hD _ (hF.2 x)))
      (.of_bound hG.1.aestronglyMeasurable D (ae_of_all _ hG.2)) (wordOp_jensen M op hf hB hφ hc h0 hD)
    _ = _ := integral_wordOp_eq_restrict M op hGm hGb
    _ ≤ _ := setIntegral_le_integral (.of_bound hGm.aestronglyMeasurable D (ae_of_all _ hGb))
      (ae_of_all _ fun x => hn (f x))

/-- Prior L¹ contraction of either letter on bounded Borel tests. -/
theorem integral_abs_wordOp_le (M : Model d) (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (∫ x, |wordTest M f [op] x| ∂M.prior) ≤ ∫ x, |f x| ∂M.prior := by
  have hφ : ConvexOn ℝ univ (abs : ℝ → ℝ) := convexOn_norm convex_univ
  exact integral_wordOp_convex_le M op hf hB hφ continuous_abs abs_zero abs_nonneg
    (fun t ht => (abs_abs t).trans_le ht)

/-- Prior L² contraction of either letter on bounded Borel tests. -/
theorem lpNorm_wordOp_le (M : Model d) (op : WordOp) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    lpNorm (wordTest M f [op]) 2 M.prior ≤ lpNorm f 2 M.prior := by
  apply (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  rw [lpNorm_two_sq_eq_integral_sq _ (wordTest_measurable_bound M hf hB [op]).1,
    lpNorm_two_sq_eq_integral_sq _ hf]
  exact integral_wordOp_convex_le M op hf hB (Even.convexOn_pow (by decide : Even 2))
    (continuous_pow 2) (by norm_num) sq_nonneg (D := B^2) (fun t ht => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2)

end NestedSampling
