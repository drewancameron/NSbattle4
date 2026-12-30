module

public import Challenge
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi

/-! # Independent pilot for the mass of the support

An independent prior sample of the row population estimates `α = π A` by the
fraction of its points in `A`. Under the constant product law the centred
fraction has the binomial Gaussian fluctuation with variance `α (1 - α)`.
The variance may vanish. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
open scoped Topology

namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E]

/-- The fraction of the first `n + 2` pilot draws lying in `A`. -/
def supportPilot (A : Set E) (n : ℕ) (ω : ℕ → E) : ℝ :=
  (∑ i ∈ Finset.range (n + 2), A.indicator (fun _ => (1 : ℝ)) (ω i)) / population n

theorem measurable_supportPilot {A : Set E} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (supportPilot A n) :=
  (Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hA).comp (measurable_pi_apply i)).div_const _

omit [MeasurableSpace E] in
/-- The pilot fraction lies in the unit interval on every stream. -/
theorem supportPilot_mem_Icc (A : Set E) (n : ℕ) (ω : ℕ → E) :
    supportPilot A n ω ∈ Icc (0 : ℝ) 1 := by
  have hN : 0 < population n := by unfold population; positivity
  have h0 : ∀ i ∈ Finset.range (n + 2), (0 : ℝ) ≤ A.indicator (fun _ => (1 : ℝ)) (ω i) :=
    fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : ∀ i ∈ Finset.range (n + 2), A.indicator (fun _ => (1 : ℝ)) (ω i) ≤ 1 :=
    fun i _ => indicator_le_self' (fun _ _ => zero_le_one) _
  refine ⟨div_nonneg (Finset.sum_nonneg h0) hN.le, ?_⟩
  rw [supportPilot, div_le_one hN]
  refine (Finset.sum_le_sum h1).trans_eq ?_
  simp [population]

/-- The indicator of a measurable set has prior mean `π A`. -/
theorem integral_supportIndicator (π : Measure E) {A : Set E} (hA : MeasurableSet A) :
    ∫ x, A.indicator (fun _ => (1 : ℝ)) x ∂π = (π A).toReal := by
  rw [integral_indicator hA, setIntegral_const]
  simp [Measure.real]

/-- The indicator of a measurable set has the Bernoulli variance. -/
theorem variance_supportIndicator (π : Measure E) [IsProbabilityMeasure π] {A : Set E}
    (hA : MeasurableSet A) :
    variance (A.indicator fun _ => (1 : ℝ)) π = (π A).toReal * (1 - (π A).toReal) := by
  have h₂ : MemLp (A.indicator fun _ => (1 : ℝ)) 2 π :=
    (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hsq : (A.indicator fun _ => (1 : ℝ)) ^ 2 = A.indicator fun _ => (1 : ℝ) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  rw [variance_eq_sub h₂, hsq, integral_supportIndicator π hA]
  ring

/-- The independent pilot fraction is asymptotically Gaussian about `α = π A`
with variance `α (1 - α)`, under the constant product law on every row. -/
theorem supportPilotCLT (π : Measure E) [IsProbabilityMeasure π] {A : Set E}
    (hA : MeasurableSet A) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (supportPilot A n ω - (π A).toReal)) atTop id
      (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => π)
      (gaussianReal 0 ((π A).toReal * (1 - (π A).toReal)).toNNReal) := by
  let P := Measure.infinitePi fun _ : ℕ => π
  let f : E → ℝ := A.indicator fun _ => (1 : ℝ)
  have hf : Measurable f := measurable_const.indicator hA
  have h₂ : MemLp f 2 π := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  let X (i : ℕ) (ω : ℕ → E) := f (ω i)
  have he (i : ℕ) : HasLaw (Function.eval i) π P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => π) i).hasLaw
  have hx (i : ℕ) : IdentDistrib (X i) f P π :=
    ((hasLaw_map hf.aemeasurable).comp (he i)).identDistrib (hasLaw_map hf.aemeasurable)
  have hind : iIndepFun X P := iIndepFun_infinitePi (fun _ => hf)
  let G := gaussianReal 0 ((π A).toReal * (1 - (π A).toReal)).toNNReal
  have hG : HasLaw id (gaussianReal 0 (variance (X 0) P).toNNReal) G := by
    rw [(hx 0).variance_eq, variance_supportIndicator π hA]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hG ((hx 0).memLp_iff.mpr h₂) hind
    (fun i => (hx i).trans (hx 0).symm)
  refine ⟨fun n => (((measurable_supportPilot hA n).sub_const _).const_mul _).aemeasurable,
    aemeasurable_id, ?_⟩
  have hlim := hclt.tendsto.comp (tendsto_add_atTop_nat 2)
  apply hlim.congr
  intro n
  apply Subtype.ext
  have hid : (fun (ω : ℕ → E) => (Real.sqrt (↑(n + 2) : ℝ))⁻¹ *
      (∑ i ∈ Finset.range (n + 2), X i ω - (↑(n + 2) : ℝ) * ∫ w, X 0 w ∂P)) =
      fun ω => Real.sqrt (population n) * (supportPilot A n ω - (π A).toReal) := by
    funext ω
    rw [(hx 0).integral_eq, integral_supportIndicator π hA]
    change _ = Real.sqrt (population n) *
      ((∑ i ∈ Finset.range (n + 2), X i ω) / population n - _)
    have hN : 0 < population n := by unfold population; positivity
    rw [show (↑(n + 2) : ℝ) = population n by simp [population]]
    rw [eq_comm, ← mul_right_inj' (Real.sqrt_pos.mpr hN).ne']
    simp only [← mul_assoc, Real.mul_self_sqrt hN.le,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hN).ne', one_mul]
    rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  change P.map _ = P.map _
  rw [hid]

end ParticleReview.RandomRank
