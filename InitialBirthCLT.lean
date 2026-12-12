module

public import InitialEmpiricalCLT
public import BirthMartingale
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Joint scalar projections of the initial cloud and the birth noise -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

private theorem charFun_row {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (h : AEMeasurable X P) (u : ℝ) :
    charFun (P.map X) u = ∫ ω, Complex.exp ((u * X ω : ℝ) * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map h (by fun_prop)]
  simp

private theorem charFun_centered (v : ℝ) (hv : 0 ≤ v) (u : ℝ) :
    charFun (gaussianReal 0 v.toNNReal) u = (Real.exp (-(u^2/2)*v) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp, Real.coe_toNNReal _ hv]
  push_cast
  congr 1
  ring

/-- Any birth statistic with Gaussian characteristic-function factorization
against the initial sigma field adds its variance to the initial empirical variance. -/
theorem initial_add_of_birth_factorization (D : SamplerData d) {g : Point d → ℝ}
    (hg : Measurable g) (h₂ : MemLp g 2 D.prior) (Y : (n : ℕ) → Noise D n → ℝ)
    (hY : ∀ n, AEMeasurable (Y n) (runLaw D n)) {v : ℝ} (hv : 0 ≤ v)
    (hstable : ∀ (A : (n : ℕ) → Noise D n → ℂ),
      (∀ n, Measurable[completedFiltration D n 0] (A n)) → (∀ n ω, ‖A n ω‖ ≤ 1) →
      ∀ u : ℝ, Tendsto (fun n => (∫ ω, A n ω * Complex.exp ((u * Y n ω : ℝ) * I) ∂runLaw D n) -
        (∫ ω, A n ω ∂runLaw D n) * (Real.exp (-(u^2/2)*v) : ℂ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (liveMean D n ω 0 g - ∫ x, g x ∂D.prior) + Y n ω) atTop id (runLaw D)
      (gaussianReal 0 (variance g D.prior + v).toNNReal) := by
  let X (n : ℕ) (ω : Noise D n) := Real.sqrt (population n) *
    (liveMean D n ω 0 g - ∫ x, g x ∂D.prior)
  have hX := initial_liveMean_clt D hg h₂
  have hX₀ n : Measurable[completedFiltration D n 0] (X n) := by
    have hm : Measurable[completedFiltration D n 0] (fun ω : Noise D n => ω.1) :=
      (comap_measurable (completedHistory D n 0)).fst
    let stat (x : Label n → Point d) := Real.sqrt (population n) *
      ((∑ i, g (x i)) / population n - ∫ x, g x ∂D.prior)
    have hs : Measurable stat := (((Finset.measurable_sum _ fun i _ =>
      hg.comp (measurable_pi_apply i)).div_const _).sub_const _).const_mul _
    exact hs.comp hm
  have hXY n : AEMeasurable (fun ω => X n ω + Y n ω) (runLaw D n) :=
    (hX.forall_aemeasurable n).add (hY n)
  apply TendstoInDistribution.of_tendsto_charFun hXY aemeasurable_id
  intro u
  let A (n : ℕ) (ω : Noise D n) := Complex.exp ((u * X n ω : ℝ) * I)
  have hm n : Measurable[completedFiltration D n 0] (A n) := by
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ((hX₀ n).const_mul u)).mul_const I)
  have hb n ω : ‖A n ω‖ ≤ 1 := by simp [A, Complex.norm_exp]
  have hI : Tendsto (fun n => ∫ ω, A n ω ∂runLaw D n) atTop
      (𝓝 (Real.exp (-(u^2/2)*variance g D.prior) : ℂ)) := by
    simpa only [charFun_row (hX.forall_aemeasurable _) u, Measure.map_id, A,
      charFun_centered _ (variance_nonneg _ _) u, X] using hX.tendsto_charFun u
  have h := (hstable A hm hb u).add (hI.mul_const (Real.exp (-(u^2/2)*v) : ℂ))
  simp only [sub_add_cancel, zero_add] at h
  rw [Measure.map_id, charFun_centered _ (add_nonneg (variance_nonneg ..) hv) u]
  simp_rw [charFun_row (hXY _) u, mul_add, ofReal_add, add_mul, Complex.exp_add]
  convert h using 2
  rw [← Complex.ofReal_mul, ← Real.exp_add]

end NestedSampling
