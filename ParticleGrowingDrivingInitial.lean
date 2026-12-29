module

public import ParticleGrowingDrivingDefs
public import InitialBirthCLT
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Adding the iid cloud to the child innovations

G2T.21, initialization block. Both rows have the same first marginal
at the same population. The factorization against the pre-seed sigma
field at batch one gives the sum of the two limiting variances. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Complex NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem initial_add_of_birth_factorization (K : ∀ n, Width n) {g : Point d → ℝ}
    (hg : Measurable g) (h₂ : MemLp g 2 M.prior) (Y : (n : ℕ) → Noise M (K n) → ℝ)
    (hY : ∀ n, AEMeasurable (Y n) (runLaw M (K n))) {v : ℝ} (hv : 0 ≤ v)
    (hstable : ∀ (A : (n : ℕ) → Noise M (K n) → ℂ),
      (∀ n, Measurable[historyFiltration M (K n) 0] (A n)) → (∀ n ω, ‖A n ω‖ ≤ 1) →
      ∀ u : ℝ, Tendsto (fun n => (∫ ω, A n ω * Complex.exp ((u * Y n ω : ℝ) * I) ∂runLaw M (K n)) -
        (∫ ω, A n ω ∂runLaw M (K n)) * (Real.exp (-(u^2/2)*v) : ℂ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => centeredRecord S (K n) ω 0 g + Y n ω) atTop id (fun n => runLaw M (K n))
      (gaussianReal 0 (variance g M.prior + v).toNNReal) := by
  let X (n : ℕ) (ω : Noise M (K n)) := centeredRecord S (K n) ω 0 g
  let stat (n : ℕ) (x : Label n → Point d) := Real.sqrt (population n) *
    ((∑ i, g (x i)) / population n - ∫ x, g x ∂M.prior)
  have hX₀ n : Measurable[historyFiltration M (K n) 0] (X n) := by
    have hm : Measurable[historyFiltration M (K n) 0] (fun ω : Noise M (K n) => ω.1) :=
      (comap_measurable (history M (K n) 0)).fst
    have hs : Measurable (stat n) := (((Finset.measurable_sum _ fun i _ =>
      hg.comp (measurable_pi_apply i)).div_const _).sub_const _).const_mul _
    simpa only [X, centeredRecord_zero, stat, Function.comp_def] using hs.comp hm
  have hXY n : AEMeasurable (fun ω => X n ω + Y n ω) (runLaw M (K n)) :=
    ((hX₀ n).mono ((historyFiltration M (K n)).le _) le_rfl).aemeasurable.add (hY n)
  apply TendstoInDistribution.of_tendsto_charFun hXY aemeasurable_id
  intro u
  let A (n : ℕ) (ω : Noise M (K n)) := Complex.exp ((u * X n ω : ℝ) * I)
  have hm n : Measurable[historyFiltration M (K n) 0] (A n) := by
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ((hX₀ n).const_mul u)).mul_const I)
  have hb n ω : ‖A n ω‖ ≤ 1 := by simp [A, Complex.norm_exp]
  have hI : Tendsto (fun n => ∫ ω, A n ω ∂runLaw M (K n)) atTop
      (𝓝 (Real.exp (-(u^2/2)*variance g M.prior) : ℂ)) := by
    have hX := initial_liveMean_clt M.toSamplerData hg h₂
    have hlim := hX.tendsto_charFun u
    simp only [charFun_row (hX.forall_aemeasurable _) u, Measure.map_id,
      charFun_centered _ (variance_nonneg _ _) u] at hlim
    refine hlim.congr (fun n => ?_)
    let Z (x : Label n → Point d) := Complex.exp ((u * stat n x : ℝ) * I)
    simp only [A, X, centeredRecord_zero, runLaw]
    change (∫ ω, Z (ω : NestedSampling.Noise M.toSamplerData n).1
      ∂NestedSampling.runLaw M.toSamplerData n) = _
    unfold NestedSampling.runLaw
    rw [integral_fun_fst Z, integral_fun_fst Z, probReal_univ, probReal_univ]
  have h := (hstable A hm hb u).add (hI.mul_const (Real.exp (-(u^2/2)*v) : ℂ))
  simp only [sub_add_cancel, zero_add] at h
  rw [Measure.map_id, charFun_centered _ (add_nonneg (variance_nonneg ..) hv) u]
  simp_rw [charFun_row (hXY _) u, mul_add, ofReal_add, add_mul, Complex.exp_add]
  convert h using 2
  rw [← Complex.ofReal_mul, ← Real.exp_add]

end ParticleReview.Growing
