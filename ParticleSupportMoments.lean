module

public import ParticleSupportPilot
import Mathlib.Probability.Independence.InfinitePi

/-! # Moments of the pilot-corrected evidence

The finite-row variance retains the product of the two marginal variances.
Its contribution vanishes after scaling by the population size. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.RandomRank

private theorem independent_product_variance {Ω : Type*} {Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → ℝ} {Y : Ξ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hx : MemLp X 2 μ) (hy : MemLp Y 2 ν) :
    variance (fun p => X p.1 * Y p.2) (μ.prod ν) =
      ((∫ y, Y y ∂ν) ^ 2 + variance Y ν) * variance X μ +
      (∫ x, X x ∂μ) ^ 2 * variance Y ν := by
  have h : MemLp (fun p => X p.1 * Y p.2) 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simp only [mul_pow]
    exact hx.integrable_sq.mul_prod hy.integrable_sq
  rw [variance_eq_sub h, variance_eq_sub hx, variance_eq_sub hy]
  simp only [Pi.pow_apply, mul_pow, integral_prod_mul]
  rw [integral_prod_mul (fun x => X x ^ 2) (fun y => Y y ^ 2)]
  ring

variable {E : Type*} [MeasurableSpace E] (π : Measure E) [IsProbabilityMeasure π]
  {A : Set E}

/-- Exact mean and population-scaled variance of the pilot on each row. -/
theorem supportPilotMoments (hA : MeasurableSet A) (n : ℕ) :
    let P := Measure.infinitePi fun _ : ℕ => π
    (∫ ω, supportPilot A n ω ∂P) = (π A).toReal ∧
    population n * variance (supportPilot A n) P = (π A).toReal * (1 - (π A).toReal) := by
  intro P
  let f : E → ℝ := A.indicator fun _ => (1 : ℝ)
  have hf : Measurable f := measurable_const.indicator hA
  have h₂ : MemLp f 2 π := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  let X (i : ℕ) (ω : ℕ → E) := f (ω i)
  have he (i : ℕ) : HasLaw (Function.eval i) π P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => π) i).hasLaw
  have hx (i : ℕ) : IdentDistrib (X i) f P π :=
    ((hasLaw_map hf.aemeasurable).comp (he i)).identDistrib (hasLaw_map hf.aemeasurable)
  have hm (i : ℕ) : MemLp (X i) 2 P := (hx i).memLp_iff.mpr h₂
  have hind : iIndepFun X P := iIndepFun_infinitePi (fun _ => hf)
  have hN : 0 < population n := by unfold population; positivity
  have hs : supportPilot A n =
      fun ω => (population n)⁻¹ * (∑ i ∈ Finset.range (n + 2), X i) ω := by
    funext ω
    simp only [supportPilot, Finset.sum_apply, div_eq_inv_mul, X, f]
  have hc : (↑(n + 2) : ℝ) = population n := by simp [population]
  rw [hs, integral_const_mul, variance_const_mul, IndepFun.variance_sum
    (fun i _ => hm i) (fun _ _ _ _ hij => hind.indepFun hij)]
  simp only [Finset.sum_apply, integral_finsetSum _ fun i _ => (hm i).integrable (by norm_num),
    fun i => (hx i).integral_eq, fun i => (hx i).variance_eq, f,
    integral_supportIndicator π hA, variance_supportIndicator π hA, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, hc]
  constructor <;> field_simp

/-- The corrected estimate inherits vanishing scaled bias. Its actual
scaled variance converges to the sum of the two independent contributions. -/
theorem supportProductMoments (hA : MeasurableSet A)
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)] (ν : ∀ n, Measure (Ξ n))
    [∀ n, IsProbabilityMeasure (ν n)] {Y : ∀ n, Ξ n → ℝ} {z w : ℝ}
    (hY : ∀ n, Measurable (Y n)) (h₂ : ∀ n, MemLp (Y n) 2 (ν n))
    (hb : Tendsto (fun n => Real.sqrt (population n) * ((∫ y, Y n y ∂ν n) - z))
      atTop (𝓝 0))
    (hv : Tendsto (fun n => population n * variance (Y n) (ν n)) atTop (𝓝 w)) :
    let α := (π A).toReal
    let P := Measure.infinitePi fun _ : ℕ => π
    let Z := fun n (p : (ℕ → E) × Ξ n) => supportPilot A n p.1 * Y n p.2
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ p, Z n p ∂P.prod (ν n)) - α * z)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Z n) (P.prod (ν n)))
      atTop (𝓝 (z ^ 2 * (α * (1 - α)) + α ^ 2 * w)) := by
  intro α P Z
  constructor
  · have h := hb.const_mul α
    rw [mul_zero] at h
    apply h.congr
    intro n
    unfold Z
    rw [integral_prod_mul, (supportPilotMoments π hA n).1]
    unfold α
    ring
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  have he : Tendsto (fun n => ∫ y, Y n y ∂ν n) atTop (𝓝 z) := by
    have h := (hb.div_atTop (Real.tendsto_sqrt_atTop.comp hN)).add_const z
    rw [zero_add] at h
    apply h.congr
    intro n
    simp only [Function.comp_apply, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hn n)).ne',
      sub_add_cancel]
  have hu : Tendsto (fun n => variance (Y n) (ν n)) atTop (𝓝 0) := by
    apply (hv.div_atTop hN).congr
    intro n
    rw [mul_div_cancel_left₀ _ (hn n).ne']
  have h := (((he.pow 2).add hu).mul_const (α * (1 - α))).add (hv.const_mul (α ^ 2))
  rw [add_zero] at h
  apply h.congr
  intro n
  have ha : MemLp (supportPilot A n) 2 P :=
    MemLp.of_bound (measurable_supportPilot hA n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (supportPilot_mem_Icc A n ω).1]
      exact (supportPilot_mem_Icc A n ω).2)
  obtain ⟨hmean, hvar⟩ := supportPilotMoments π hA n
  unfold Z α
  rw [independent_product_variance (measurable_supportPilot hA n) (hY n) ha (h₂ n),
    hmean, ← hvar]
  ring

end ParticleReview.RandomRank
