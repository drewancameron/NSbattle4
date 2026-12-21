module

public import RefreshDraw
import RefreshBalance
import FluidTrim

/-! # Independent prior draws with strict destination rejection

A draw outside the cut consumes an attempt and retains the current position.
The original seed persists through the entire walk with the all-reject
weight. The remaining weight multiplies the constrained prior mean.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} (M : Model d)

/-- At every attempt the unconstrained move draws from the original prior
independently of the current position. -/
def priorRedraw : RefreshSchedule M :=
  ofKernels M (fun _ => Kernel.const (Point d) M.prior) (fun _ => inferInstance)

theorem priorRedraw_moves : (priorRedraw M).moves =
    List.replicate M.T (Kernel.const (Point d) M.prior) :=
  List.ofFn_const M.T _

theorem priorRedraw_factor_reversible :
    (Kernel.const (Point d) M.prior).IsReversible M.prior := by
  intro A B hA hB
  simp only [Kernel.const_apply, setLIntegral_const, mul_comm]

theorem priorRedraw_reversible : (priorRedraw M).Reversible :=
  fun _ => priorRedraw_factor_reversible M

/-- One strict attempt. This holds even when the seed itself fails the cut. -/
theorem priorRedraw_step {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    refreshStep M (Kernel.const (Point d) M.prior) (r t) f x =
      (1 - r t) * f x + r t * fluidLiveMean M t f := by
  let A := {y | M.mass y < r t}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hr : 0 < r t := Real.exp_pos _
  have hmass : M.prior.real A = r t := by
    have h := fluidLiveMean_one M ht
    rw [fluidLiveMean_eq_setIntegral, setIntegral_one_eq_measureReal,
      div_eq_iff hr.ne',one_mul] at h
    exact h
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  change (∫ y, A.piecewise f (fun _ => f x) y ∂M.prior) = _
  rw [integral_piecewise hA hi.integrableOn integrableOn_const, setIntegral_const,
    smul_eq_mul,probReal_compl_eq_one_sub hA, hmass,fluidLiveMean_eq_setIntegral,
    mul_div_cancel₀ _ hr.ne',add_comm]

/-- The exact finite-attempt fresh-or-copy weights. The formula has no
restriction on x and includes the unit-mass endpoint t=0. -/
theorem priorRedraw_product {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    refreshProduct M (priorRedraw M).moves (r t) f x =
      (1-r t)^M.T * f x + (1-(1-r t)^M.T) * fluidLiveMean M t f := by
  rw [priorRedraw_moves]
  generalize M.T = k
  induction k with
  | zero => simp [refreshProduct]
  | succ k ih =>
    let R := Kernel.const (Point d) M.prior
    let Rs := List.replicate k R
    have hRs : ∀ K ∈ Rs, IsMarkovKernel K := by
      intro K hK
      rw [(List.mem_replicate.mp hK).2]
      infer_instance
    have hrev : ∀ K ∈ Rs, K.IsReversible M.prior := by
      intro K hK
      rw [(List.mem_replicate.mp hK).2]
      exact priorRedraw_factor_reversible M
    rw [List.replicate_succ]
    change refreshStep M R (r t) (refreshProduct M Rs (r t) f) x = _
    rw [priorRedraw_step M ht (measurable_refreshProduct M Rs hRs _ hf)
      (abs_refreshProduct_le M Rs hRs _ hb),
      fluidLiveMean_refreshProduct M Rs hRs hrev t hf hb, ih, pow_succ]
    ring

end NestedSampling.RefreshSchedule
