module

public import EvidenceProposalDensity
public import KernelInvariance
public import MassRegularity
public import InitialEmpiricalCLT
import Mathlib.MeasureTheory.Group.Integral

/-! # Prior quadrature for one physical Metropolis attempt

The admitted part uses the translated proposal density relative to the
prior. The rejection probability stays at the seed. In the empirical limit
below the seed, test and potential threshold are all deterministic.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d n : ℕ} {q : Point d → ℝ}

/-- Proposal factor before the strict likelihood constraint. -/
def priorMoveFactor (M : Model d) (q : Point d → ℝ) (x y : Point d) : ℝ :=
  q (y-x) / max (M.p x) (M.p y)

theorem measurable_priorMoveFactor (M : Model d) (hq : Measurable q) (x : Point d) :
    Measurable (priorMoveFactor M q x) :=
  (hq.comp (measurable_id.sub_const x)).div (measurable_const.max M.p_smooth.continuous.measurable)

theorem abs_priorMoveFactor_le (M : Model d) {Q : ℝ} (hQ : ∀ e, |q e| ≤ Q)
    (x y : Point d) : |priorMoveFactor M q x y| ≤ Q / M.p x := by
  have hmax := (M.p_pos x).trans_le (le_max_left (M.p x) (M.p y))
  rw [priorMoveFactor,abs_div,abs_of_pos hmax]
  exact div_le_div₀ ((abs_nonneg _).trans (hQ 0)) (hQ _) (M.p_pos x) (le_max_left _ _)

private theorem prior_mul_move (M : Model d) (x y : Point d) :
    M.p y * priorMoveFactor M q x y = q (y-x) * min 1 (M.p y / M.p x) := by
  have hx := M.p_pos x
  have hy := M.p_pos y
  unfold priorMoveFactor
  rcases le_total (M.p x) (M.p y) with h|h
  · rw [max_eq_right h, min_eq_left ((one_le_div hx).mpr h)]
    field_simp
  · rw [max_eq_left h, min_eq_right ((div_le_one hx).mpr h)]
    ring

/-- Prior-density representation of the admitted part for an arbitrary
measurable density of the physical Gaussian increment. -/
theorem integral_admitted_eq_prior (M : Model d) (hq : Measurable q) (hq0 : ∀ e, 0 ≤ q e)
    (hlaw : M.proposal = volume.withDensity (fun e => ENNReal.ofReal (q e)))
    (a : ℝ) (x : Point d) (g : Point d → ℝ) :
    (∫ e, massAcceptance M a x (x+e) * g (x+e) ∂M.proposal) =
      ∫ y, cutTest M a (fun y => priorMoveFactor M q x y * g y) y ∂M.prior := by
  change _ = ∫ y, _ ∂volume.withDensity (fun y => ENNReal.ofReal (M.p y))
  rw [hlaw, integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul M.p_smooth.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  conv_rhs => rw [← integral_add_left_eq_self _ x]
  apply integral_congr_ae (ae_of_all _ _)
  intro e
  simp only [ENNReal.toReal_ofReal (hq0 _), ENNReal.toReal_ofReal (M.p_pos _).le,
    smul_eq_mul, massAcceptance, cutTest]
  split
  · rw [← mul_assoc, ← mul_assoc, prior_mul_move, add_sub_cancel_left]
  · simp

/-- The value at x accounts for holding on every rejection. -/
theorem attemptTest_eq_prior_quadrature (M : Model d) (hq : Measurable q) (hq0 : ∀ e, 0 ≤ q e)
    (hlaw : M.proposal = volume.withDensity (fun e => ENNReal.ofReal (q e)))
    (a : ℝ) (x : Point d) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) :
    attemptTest M a f x = f x +
      ∫ y, cutTest M a (fun y => priorMoveFactor M q x y * (f y - f x)) y ∂M.prior := by
  have hi : Integrable (fun e => attemptPayoff M a f (x,e)) M.proposal :=
    .of_bound ((measurable_attemptPayoff M a hf).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun e => abs_attemptPayoff_le M a hb (x,e))
  rw [attemptTest_eq_integral, ← integral_admitted_eq_prior M hq hq0 hlaw a x
    (fun y => f y - f x)]
  have he (e : Point d) : massAcceptance M a x (x+e) * (f (x+e)-f x) =
      attemptPayoff M a f (x,e) - f x := by unfold attemptPayoff; dsimp; ring
  simp only [he, integral_sub hi (integrable_const (f x)), integral_const, probReal_univ,
    one_smul, add_sub_cancel]

/-- A deterministic strict potential threshold. The true prior CDF appears
only in the comparison, never in the summand. -/
def potentialMoveIncrement (M : Model d) (q : Point d → ℝ) (v : ℝ)
    (f : Point d → ℝ) (x y : Point d) : ℝ :=
  if M.V y < v then priorMoveFactor M q x y * (f y - f x) else 0

theorem attemptTest_eq_potential_quadrature (M : Model d) (hq : Measurable q)
    (hq0 : ∀ e, 0 ≤ q e) (hlaw : M.proposal = volume.withDensity (fun e => ENNReal.ofReal (q e)))
    {v : ℝ} (hv : 0 ≤ v) (x : Point d) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) :
    attemptTest M (M.sublevelCDF v) f x =
      f x + ∫ y, potentialMoveIncrement M q v f x y ∂M.prior := by
  rw [attemptTest_eq_prior_quadrature M hq hq0 hlaw _ x hf hb]
  congr 1
  apply integral_congr_ae (ae_of_all _ _)
  intro y
  have h : M.mass y < M.sublevelCDF v ↔ M.V y < v :=
    M.strictMonoOn_sublevelCDF.lt_iff_lt (M.V_nonneg y) hv
  simp only [cutTest, potentialMoveIncrement, h]

/-- Linear prior quadrature for a fixed seed, test and threshold. This raw
approximation need not have nonnegative holding weight in a finite cloud. -/
def potentialAttemptQuadrature (M : Model d) (q : Point d → ℝ) (X : Label n → Point d)
    (v : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  f x + (∑ i, potentialMoveIncrement M q v f x (X i)) / population n

theorem potentialAttemptQuadrature_consistent (M : Model d) (hq : Measurable q)
    (hq0 : ∀ e, 0 ≤ q e) (hlaw : M.proposal = volume.withDensity (fun e => ENNReal.ofReal (q e)))
    {Q : ℝ} (hQ : ∀ e, |q e| ≤ Q) {v : ℝ} (hv : 0 ≤ v) (x : Point d)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |potentialAttemptQuadrature M q ω.1 v f x -
        attemptTest M (M.sublevelCDF v) f x|}) atTop (𝓝 0) := by
  have hm : Measurable (potentialMoveIncrement M q v f x) :=
    Measurable.ite (measurableSet_lt M.V_smooth.continuous.measurable measurable_const)
      ((measurable_priorMoveFactor M hq x).mul (hf.sub_const _)) measurable_const
  have hi : Integrable (potentialMoveIncrement M q v f x) M.prior := by
    have hB := (abs_nonneg _).trans (hb x)
    have hqB := (abs_nonneg _).trans (abs_priorMoveFactor_le M hQ x x)
    apply Integrable.of_bound hm.aestronglyMeasurable (Q / M.p x * (B+B))
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, potentialMoveIncrement]
    split
    · rw [abs_mul]
      exact mul_le_mul (abs_priorMoveFactor_le M hQ x y)
        ((abs_sub ..).trans (add_le_add (hb y) (hb x))) (abs_nonneg _) hqB
    · rw [abs_zero]; positivity
  simp only [attemptTest_eq_potential_quadrature M hq hq0 hlaw hv x hf hb,
    potentialAttemptQuadrature, add_sub_add_left_eq_sub]
  exact initial_liveMean_lln M.toSamplerData hm hi hε

/-- Normalization by the larger of one and the admitted mass is inert in
the population identity. This also covers the two endpoint cuts. -/
theorem admitted_prior_quadrature_le_one (M : Model d) (hq : Measurable q)
    (hq0 : ∀ e, 0 ≤ q e) (hlaw : M.proposal = volume.withDensity (fun e => ENNReal.ofReal (q e)))
    (a : ℝ) (x : Point d) :
    (∫ y, cutTest M a (priorMoveFactor M q x) y ∂M.prior) ≤ 1 := by
  have he := integral_admitted_eq_prior M hq hq0 hlaw a x (fun _ => 1)
  simp only [mul_one] at he
  rw [← he]
  apply (le_abs_self _).trans
  have h (e : Point d) : |massAcceptance M a x (x+e)| ≤ 1 := by
    have h := massAcceptance_mem_Icc M a x (x+e)
    rw [abs_of_nonneg h.1]
    exact h.2
  simpa using norm_integral_le_of_norm_le_const (μ := M.proposal)
    (f := fun e => massAcceptance M a x (x+e)) (C := 1) (ae_of_all _ h)

theorem attemptTest_eq_gaussian_potential_quadrature (M : Model d)
    {v : ℝ} (hv : 0 ≤ v) (x : Point d) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) :
    attemptTest M (M.sublevelCDF v) f x =
      f x + ∫ y, potentialMoveIncrement M M.toSamplerData.proposalDensity v f x y ∂M.prior :=
  attemptTest_eq_potential_quadrature M M.toSamplerData.measurable_proposalDensity
    M.toSamplerData.proposalDensity_nonneg M.toSamplerData.proposal_eq_withDensity hv x hf hb

theorem gaussianPotentialAttemptQuadrature_consistent (M : Model d)
    {v : ℝ} (hv : 0 ≤ v) (x : Point d) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ y, |f y| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |potentialAttemptQuadrature M M.toSamplerData.proposalDensity ω.1 v f x -
        attemptTest M (M.sublevelCDF v) f x|}) atTop (𝓝 0) :=
  potentialAttemptQuadrature_consistent M M.toSamplerData.measurable_proposalDensity
    M.toSamplerData.proposalDensity_nonneg M.toSamplerData.proposal_eq_withDensity
    (Q := M.toSamplerData.proposalDensityBound)
    (fun e => (abs_of_nonneg (M.toSamplerData.proposalDensity_nonneg e)).trans_le
      (M.toSamplerData.proposalDensity_le e)) hv x hf hb hε

end NestedSampling
