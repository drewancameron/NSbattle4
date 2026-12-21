module

public import HistoricalConcentration
public import RecordDiffuseness

/-! # Prior domination from historical concentration (G3.10)

The endpoint test may see a fraction of the last event. The argument only uses
the positive comparison bound behind G3.10, with no spatial density estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NestedSampling
variable {d : ℕ}

/-- The actual row probability at the interpolated horizon, including H = 0.
The test can be any bounded nonnegative Borel function. -/
theorem recordAt_exponential_tail (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hn : 0 ≤ f) {B : ℝ} (hB : 0 < B)
    (hb : ∀ x, f x ≤ B) (η : ℝ) :
    let K := historyConcentrationConstant M H
    (runLaw M.toSamplerData n).real {ω | 2*K*(∫ x, f x ∂M.prior) + η < recordAt M n ω H f}
      ≤ Real.exp (-(η/(K*B) * population n)) := by
  intro K
  let J := ⌈population n * H⌉₊
  have hK : 0 < K := Real.exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hceil : H ≤ (J:ℝ)/population n := (le_div_iff₀' hN).mpr (Nat.le_ceil _)
  have heq : population n * ((J:ℝ)/population n) = J := by field_simp
  have hstep (ω : Noise M.toSamplerData n) : recordAt M n ω H f ≤ recordMean M n ω J f := by
    simpa [recordAt, completed, heq] using recordAt_mono_time M n ω hH hceil hn
  have he : K * B * (η / (K * B) * population n) / population n = η := by field_simp
  have h := recordMean_exponential_tail M n J hH le_rfl hf hn hB hb (η/(K*B) * population n)
  dsimp only at h
  rw [show historyConcentrationConstant M H = K from rfl, he] at h
  exact (measureReal_mono fun ω hω => lt_of_lt_of_le hω (hstep ω)).trans h

/-- The endpoint interface is satisfied with zero coefficient of volume. -/
theorem recordEndpointTail_of_concentration (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    RecordEndpointTail M H (2 * historyConcentrationConstant M H).toNNReal 0 := by
  intro f hf _ η hη
  let K := historyConcentrationConstant M H
  let B := ‖f‖ + 1
  have hK : 0 < K := Real.exp_pos _
  have hB : 0 < B := by unfold B; positivity
  have hb (x) : f x ≤ B :=
    (le_abs_self _).trans ((f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one))
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hN.const_mul_atTop (div_pos hη (mul_pos hK hB)))
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(η/(K*B) * population n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro n
  dsimp only
  rw [← ofReal_measureReal (μ := runLaw M.toSamplerData n)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Real.coe_toNNReal _ (mul_pos zero_lt_two (show 0 < historyConcentrationConstant M H from hK)).le, NNReal.coe_zero, zero_mul, add_zero]
    using (recordAt_exponential_tail M n hH f.continuous.measurable hf hB hb η)

/-- All limit times and Borel sets share this deterministic prior bound. -/
theorem ae_recordPathLimit_le_prior_of_concentration (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _), ∀ t, (p t : Measure (Point d)) ≤
      (2 * historyConcentrationConstant M H).toNNReal • M.prior := by
  simpa only [zero_smul, add_zero] using ae_recordPathLimit_le_prior_add_volume M hH
    (recordEndpointTail_of_concentration M hH) row hr hlim

/-- The exceptional null set is independent of the time and mass level. -/
theorem ae_recordPathLimit_diffuse_of_concentration (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    {Q : ProbabilityMeasure C(Icc 0 H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    ∀ᵐ p : C(Icc 0 H, FiniteMeasure (Point d)) ∂(Q : Measure _), ∀ (t : Icc 0 H) (u : ℝ),
      (p t : Measure (Point d)) {x | M.mass x = u} = 0 :=
  ae_recordPathLimit_null_mass_levels M hH (recordEndpointTail_of_concentration M hH) row hr hlim

end NestedSampling
