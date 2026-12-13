module

public import BackwardNoiseEquation
public import GeneratorWordClosure
public import EvidenceCentre
public import EvidenceResponseBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Physical and projected backward tests for evidence (G5.56, G5.58, G5.61) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

private theorem response_generator (M : Model d) {u : ℝ} (hu : 0 < u)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (backwardGenerator M u f) ∧ ∀ x, |backwardGenerator M u f x| ≤ 2*B := by
  have hr : r u ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  refine ⟨?_, abs_backwardGenerator_le M u hb
    (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)⟩
  rw [backwardGenerator, ite_eq_right hu.ne']
  exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((measurable_iterate_attemptTest M _ M.T hf).sub measurable_const) measurable_const

private theorem response_generator_sub (M : Model d) {u : ℝ} (hu : 0 < u)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C) (c : ℝ) :
    backwardGenerator M u (fun y => f y - c * g y) =
      fun y => backwardGenerator M u f y - c * backwardGenerator M u g y := by
  have hr : r u ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
  let a : Icc (0:ℝ) 1 := ⟨r u, hr.1.le, hr.2.le⟩
  have hunit := surface_unit_of_model M _ hr
  have hτ : tau M (r u) (fun y => f y - c * g y) = tau M (r u) f - c * tau M (r u) g := by
    simp only [tau, sub_mul, mul_assoc c]
    rw [integral_sub (M.integrableOn_shell_of_tau_unit hunit hf hb)
      ((M.integrableOn_shell_of_tau_unit hunit hg hc).const_mul c), integral_const_mul]
  have h := wordOp_sub M (.inflow a) hf (g := c • g) (hg.const_mul c) hb
    (fun x => (abs_mul c (g x)).trans_le (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg c)))
  rw [wordOp_smul] at h
  funext x
  by_cases hx : M.mass x < r u
  · have h' := congrFun h x
    simp only [wordTest, cutTest, a, ite_eq_left hx, Pi.smul_apply, smul_eq_mul] at h'
    simp only [backwardGenerator, ite_eq_right hu.ne', cutTest, ite_eq_left hx, hτ, h']
    ring
  · simp [backwardGenerator, hu.ne', cutTest, hx]

/-- Linearity of the physical backward series on bounded Borel representatives. -/
theorem backward_sub_mul (M : Model d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C) (c : ℝ) (x : Point d) :
    backward M s t (fun y => f y - c * g y) x =
      backward M s t f x - c * backward M s t g x := by
  have hsum := (backwardRegular_of_model M t f hf ⟨B,hb⟩ s t hs hst le_rfl).2.2.2.1 x
  have hsum' := (backwardRegular_of_model M t g hg ⟨C,hc⟩ s t hs hst le_rfl).2.2.2.1 x
  unfold backward
  rw [← tsum_mul_left, ← hsum.tsum_sub (hsum'.mul_left c)]
  apply tsum_congr
  intro k
  clear hsum hsum'
  induction k generalizing t f g B C with
  | zero => rfl
  | succ k ih =>
    have hdiff y : |f y - c * g y| ≤ B + |c| * C :=
      (abs_sub ..).trans (add_le_add (hb y)
        ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hc y) (abs_nonneg c))))
    have h₁ := backwardTerm_succ_integral_last M hs hst hf ⟨B,hb⟩ k x
    have h₂ := backwardTerm_succ_integral_last M hs hst hg ⟨C,hc⟩ k x
    rw [(backwardTerm_succ_integral_last M hs hst (f := fun y => f y - c * g y)
      (hf.sub (hg.const_mul c)) ⟨_,hdiff⟩ k x).2,
      h₁.2, h₂.2, ← integral_const_mul, ← integral_sub h₁.1 (h₂.1.const_mul c)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hp := hs.trans_lt hu.1
    obtain ⟨hF,bF⟩ := response_generator M hp hf hb
    obtain ⟨hG,bG⟩ := response_generator M hp hg hc
    dsimp only
    rw [response_generator_sub M hp hf hg hb hc]
    exact ih hu.1.le hF hG bF bG

/-- Integrate the terminal-time equation against the exponential weight. -/
private theorem response_product (M : Model d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    let D u := r u * (backward M s u (backwardGenerator M u f) x - backward M s u f x)
    IntervalIntegrable D volume s t ∧
      (∫ u in s..t, D u) = r t * backward M s t f x - r s * f x := by
  intro D
  let g u := backward M s u (backwardGenerator M u f) x
  have hi : IntervalIntegrable g volume s t := by
    simpa only [integral_dirac] using
      (integral_backward_eq_add_integral_generator M (Measure.dirac x) hs hst hf hb).1
  let U u := f x + ∫ v in s..u, g v
  have hU {u} (hu : s ≤ u) : U u = backward M s u f x :=
    (backward_eq_add_integral_generator M hs hu hf hb x).symm
  have hA : AbsolutelyContinuousOnInterval U s t :=
    (contDiffOn_const.absolutelyContinuousOnInterval).add
      (hi.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))
  have hR : AbsolutelyContinuousOnInterval r s t :=
    (show ContDiffOn ℝ 1 r (uIcc s t) by unfold r; fun_prop).absolutelyContinuousOnInterval
  have hprod := hR.fun_mul hA
  have he : ∀ᵐ u, u ∈ uIoc s t → deriv (fun v => r v * U v) u = D u := by
    filter_upwards [hi.ae_hasDerivAt_integral] with u hu hut
    have h₁ : HasDerivAt r (-r u) u := by
      simpa [r] using! (hasDerivAt_id' u).neg.exp
    have h₂ : HasDerivAt U (g u) u :=
      (hu (uIoc_subset_uIcc hut) s (by simp)).const_add (f x)
    convert (h₁.mul h₂).deriv using 1
    rw [hU ((uIoc_of_le hst ▸ hut : u ∈ Ioc s t).1.le)]
    dsimp [D, g]
    ring
  constructor
  · exact hprod.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he)
  · rw [← intervalIntegral.integral_congr_ae he, hprod.integral_deriv_eq_sub]
    rw [hU hst]
    simp [U]

/-- The shell term from the generator cancels the one in the live response.
Only interior masses are used. -/
theorem markedResponse_cancel (M : Model d) {φ : Point d → ℝ} (hφ : EvidenceBounds.BB φ) {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u)
    (x : Point d) :
    backward M s u (markedForcing M φ u) x - backward M s u (backwardGenerator M u φ) x =
      -backward M s u (cutTest M (r u) φ) x +
      tau M (r u) φ * backward M s u (cutTest M (r u) (fun _ => 1)) x := by
  have hu := hs.trans_lt hsu
  let a : Icc (0:ℝ) 1 := ⟨r u, (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)⟩
  have hL := hφ.meas
  obtain ⟨_,bL⟩ := hφ.bound
  let P := wordTest M φ [.inflow a]
  let F := wordTest M φ [.cut a]
  let G := wordTest M (fun _ => 1) [.cut a]
  have hP := wordTest_measurable_bound M hL bL [.inflow a]
  have hF := wordTest_measurable_bound M hL bL [.cut a]
  have hG := wordTest_measurable_bound M (f := fun _ => 1) measurable_const
    (fun _ => le_refl |(1:ℝ)|) [.cut a]
  have he : markedForcing M φ u = fun y => P y - 1 * F y := by
    funext y
    by_cases h : M.mass y < r u <;> simp [markedForcing, P, F, wordTest, a, cutTest, h]
  have ha : backwardGenerator M u φ =
      fun y => P y - tau M (r u) φ * G y := by
    funext y
    by_cases h : M.mass y < r u <;> simp [backwardGenerator, hu.ne', P, G, wordTest, a, cutTest, h]
  rw [he, ha, backward_sub_mul M hs hsu.le hP.1 hF.1 hP.2 hF.2,
    backward_sub_mul M hs hsu.le hP.1 hG.1 hP.2 hG.2]
  change backward M s u P x - 1 * backward M s u F x -
    (backward M s u P x - tau M (r u) φ * backward M s u G x) =
    -backward M s u F x + tau M (r u) φ * backward M s u G x
  ring

/-- G5.61 equals the projected record and live response of G5.58 at each
physical point. The initial response uses the same formula at `s = 0`. -/
theorem markedResponse_eq_projected (M : Model d) {φ : Point d → ℝ} (hφ : EvidenceBounds.BB φ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Point d) :
    markedResponse M φ s t x = r t * backward M s t φ x +
      ∫ u in Ioo s t, r u * (backward M s u φ x -
        backward M s u (cutTest M (r u) φ) x +
        tau M (r u) φ * backward M s u (cutTest M (r u) (fun _ => 1)) x) := by
  have hL := hφ.meas
  obtain ⟨_,bL⟩ := hφ.bound
  obtain ⟨hi, he⟩ := response_product M hs hst hL bL x
  have hb := intervalIntegrable_markedForcing_response M hφ hs hst x
  have h := intervalIntegral.integral_sub hb hi
  rw [he] at h
  unfold markedResponse
  refine Eq.trans (Eq.trans ?_ (congrArg (r t * backward M s t φ x + ·) h.symm))
    (congrArg (r t * backward M s t φ x + ·) ?_)
  · ring
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only
  linear_combination r u * markedResponse_cancel M hφ hs hu.1 x

theorem evidenceResponse_eq_projected (M : Model d) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (x : Point d) :
    evidenceResponse M s t x = r t * backward M s t M.likelihood x +
      ∫ u in Ioo s t, r u * (backward M s u M.likelihood x -
        backward M s u (cutTest M (r u) M.likelihood) x +
        tau M (r u) M.likelihood * backward M s u (cutTest M (r u) (fun _ => 1)) x) :=
  markedResponse_eq_projected M (EvidenceBounds.likelihood M) hs hst x

end NestedSampling
