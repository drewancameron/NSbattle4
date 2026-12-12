module

public import BirthBracket
public import ParticleObservableLLN
import Mathlib.Topology.MetricSpace.Algebra

/-! # Predictable birth covariance on fixed bounded continuous tests -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

private theorem fluid_level_null (M : Model d) (s a : ℝ) :
    fluidRecordLaw M s {x | M.mass x = a} = 0 := by
  let := nullSingleton_fluidRecordLaw_mass M s
  change (fluidRecordLaw M s) (M.mass ⁻¹' {a}) = 0
  simpa only [Measure.map_apply M.measurable_mass (measurableSet_singleton a)] using
    (measure_singleton (μ := (fluidRecordLaw M s).map M.mass) a)

theorem continuous_fluidLiveMean_on_clock (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f : Point d →ᵇ ℝ) : Continuous (fun t : ClockInterval H => fluidLiveMean M t f) := by
  let q : C(ClockInterval H, ℝ) := ⟨fun t => r t, Real.continuous_exp.comp continuous_subtype_val.neg⟩
  have hc := (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp
    (continuous_strictTrim M (fluidRecordPath M hH) q (fun t => fluid_level_null M t (q t)))
  exact hc.congr (fun t => fluidRecordPath_integral_cut M hH t f)

/-- At event k+1 the conditional mean, under the actual deletion history, tends
to the fluid live mean of the test, uniformly over completed event indices. -/
theorem tendstoUniformly_survivorBirthMean_of_fluidRecordPath (M : Model d) {H : ℝ}
    (hH : 0 ≤ H) (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    (ω : ∀ i, Noise M.toSamplerData (row i))
    (hp : Tendsto (fun i => recordMeasurePath M (row i) (ω i) H) atTop (𝓝 (fluidRecordPath M hH)))
    (hinj : ∀ i k, InjOn M.mass (recordedSites M.toSamplerData (row i) (ω i) k))
    (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun i (t : ClockInterval H) =>
      let k := completed (row i) t
      survivorBirthMean M.toSamplerData (live M.toSamplerData (row i) (ω i) k) ((ω i).2 k).1 f)
      (fun t => fluidLiveMean M t f) atTop := by
  let q := fluidCutoffPath H
  have h := tendstoUniformly_survivorBirthMean_of_recordPath M row hr ω (q := q) hp
    (fun t => prior_le_fluidRecordLaw M t.2.1) (fun t a => fluid_level_null M t a)
    (fluidRecordPath_cut_mass M hH) hinj f
  have he (t : ClockInterval H) :
      (∫ x in {x | M.mass x < q t}, replacementTest M (q t) f x
        ∂(fluidRecordPath M hH t : Measure _)) = fluidLiveMean M t f :=
    (fluidRecordPath_integral_cut M hH t _).trans (fluidLiveMean_replacementTest M t f.continuous.measurable f.norm_coe_le_norm)
  simpa only [he] using h

/-- The fixed-test conditional covariance of the next birth converges
uniformly on the horizon along physical records converging to the fluid path. -/
theorem tendstoUniformly_birthPredictableCov_of_fluidRecordPath (M : Model d) {H : ℝ}
    (hH : 0 ≤ H) (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    (ω : ∀ i, Noise M.toSamplerData (row i))
    (hp : Tendsto (fun i => recordMeasurePath M (row i) (ω i) H) atTop (𝓝 (fluidRecordPath M hH)))
    (hinj : ∀ i k, InjOn M.mass (recordedSites M.toSamplerData (row i) (ω i) k))
    (f g : Point d →ᵇ ℝ) :
    TendstoUniformly (fun i (t : ClockInterval H) =>
      birthPredictableCov M.toSamplerData (row i) (completed (row i) t) f g (ω i))
      (fun t => testCov (fluidLiveMean M t) f g) atTop := by
  have h := tendstoUniformly_survivorBirthMean_of_fluidRecordPath M hH row hr ω hp hinj
  have hf := (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace).mpr (h f)
  have hg := (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace).mpr (h g)
  exact (h (f*g)).sub (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
    (hf.mul₀ hg (continuous_fluidLiveMean_on_clock M hH f) (continuous_fluidLiveMean_on_clock M hH g)))

theorem abs_birthPredictableCov_le (M : Model d) (n k : ℕ)
    (ω : Noise M.toSamplerData n) (f g : Point d →ᵇ ℝ) :
    |birthPredictableCov M.toSamplerData n k f g ω| ≤ ‖f*g‖ + ‖f‖ * ‖g‖ := by
  let p (h : Point d →ᵇ ℝ) := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k)
    (ω.2 k).1 h
  have hb (h : Point d →ᵇ ℝ) : |p h| ≤ ‖h‖ :=
    abs_survivorBirthMean_le M.toSamplerData _ _ _ h.norm_coe_le_norm
  change |p (f*g) - p f * p g| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (hb _) (mul_le_mul (hb f) (hb g) (abs_nonneg _) (norm_nonneg _))

/-- Integrating a uniformly convergent row of bounded cell values and dropping
the fractional last cell preserves uniform convergence on a compact horizon. -/
theorem tendstoUniformly_completed_sum {H : ℝ} (hH : 0 ≤ H) (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) (p : ℕ → ℕ → ℝ) {C : ℝ} (hb : ∀ i k, |p i k| ≤ C)
    {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 H))
    (hc : TendstoUniformly (fun i (t : ClockInterval H) => p i (completed (row i) t))
      (fun t => v t) atTop) :
    TendstoUniformly (fun i (t : ClockInterval H) =>
      (∑ k ∈ Finset.range (completed (row i) t), p i k) / population (row i))
      (fun t => ∫ s in 0..(t : ℝ), v s) atTop := by
  have hrem : Tendsto (fun i => C / population (row i)) atTop (𝓝 0) :=
    (Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _).comp hr
  rw [Metric.tendstoUniformly_iff] at hc ⊢
  intro ε hε
  let η := (ε/2) / (H+1)
  have hη : 0 < η := div_pos (half_pos hε) (by linarith)
  filter_upwards [hc η hη, hrem.eventually_lt_const (half_pos hε)] with i hi hsmall
  intro t
  let n := row i
  let N := population n
  let k := completed n t
  let F (s : ℝ) := p i (completed n s)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hF : IntervalIntegrable F volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).mpr
    have hm : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
    exact IntegrableOn.of_bound measure_Ioc_lt_top (Measurable.of_discrete.comp hm).aestronglyMeasurable
      C (ae_of_all _ fun s => hb i (completed n s))
  have hV : IntervalIntegrable v volume 0 t :=
    (hv.mono (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
  have h₁ : |(∫ s in 0..(t:ℝ), v s) - ∫ s in 0..(t:ℝ), F s| ≤ ε/2 := by
    rw [← intervalIntegral.integral_sub hV hF, ← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ)) (f := fun s => v s - F s) (C := η) ?_).trans
    · rw [sub_zero, abs_of_nonneg t.2.1]
      calc
        η * (t : ℝ) ≤ η * (H+1) := mul_le_mul_of_nonneg_left (by linarith [t.2.2]) hη.le
        _ = ε/2 := div_mul_cancel₀ _ (by linarith)
    · intro x hx
      rw [uIoc_of_le t.2.1] at hx
      exact (hi ⟨x, hx.1.le, hx.2.trans t.2.2⟩).le
  have hfrac : 0 ≤ N*(t:ℝ) - k := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1))
  have hfrac' : N*(t:ℝ) - k ≤ 1 := by
    have h := Nat.lt_floor_add_one (N*(t:ℝ))
    change N*(t:ℝ) - ⌊N*(t:ℝ)⌋₊ ≤ 1
    linarith
  have h₂ : |(∫ s in 0..(t:ℝ), F s) - (∑ j ∈ Finset.range k, p i j)/N| ≤ C/N := by
    rw [show (∫ s in 0..(t:ℝ), F s) = _ from integral_completed_step n (p i) t.2.1]
    change |(_ + (N*(t:ℝ)-k)*p i k)/N - _/N| ≤ _
    rw [add_div, add_sub_cancel_left, abs_div, abs_of_pos hN, abs_mul, abs_of_nonneg hfrac]
    apply div_le_div_of_nonneg_right _ hN.le
    exact (mul_le_mul_of_nonneg_right hfrac' (abs_nonneg _)).trans (by simpa using hb i k)
  exact (dist_triangle _ (∫ s in 0..(t:ℝ), F s) _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ (h₂.trans_lt hsmall)).trans_eq (add_halves ε))

/-- The completed predictable bracket scaled by 1/N converges uniformly along
fluid-limit record paths to the integrated fluid covariance of the fixed tests. -/
theorem tendstoUniformly_birthBracket_of_fluidRecordPath (M : Model d) {H : ℝ}
    (hH : 0 ≤ H) (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    (ω : ∀ i, Noise M.toSamplerData (row i))
    (hp : Tendsto (fun i => recordMeasurePath M (row i) (ω i) H) atTop (𝓝 (fluidRecordPath M hH)))
    (hinj : ∀ i k, InjOn M.mass (recordedSites M.toSamplerData (row i) (ω i) k))
    (f g : Point d →ᵇ ℝ) :
    TendstoUniformly (fun i (t : ClockInterval H) =>
      (∑ k ∈ Finset.range (completed (row i) t), birthPredictableCov M.toSamplerData
        (row i) k f g (ω i)) / population (row i))
      (fun t => ∫ s in 0..(t : ℝ), testCov (fluidLiveMean M s) f g) atTop := by
  apply tendstoUniformly_completed_sum hH row hr _ (fun i k => abs_birthPredictableCov_le M _ k _ f g)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_fluidLiveMean_on_clock M hH (f*g)).sub
      ((continuous_fluidLiveMean_on_clock M hH f).mul (continuous_fluidLiveMean_on_clock M hH g))
  · exact tendstoUniformly_birthPredictableCov_of_fluidRecordPath M hH row hr ω hp hinj f g

/-- Joint uniform convergence in actual row probability of the deletion-history
covariance at the next event and the completed scaled bracket through time t. -/
theorem birthPredictableBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : Point d →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ |testCov (fluidLiveMean M t) f g -
        birthPredictableCov M.toSamplerData n (completed n t) f g ω| ∨
      ε ≤ |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) f g) -
        (∑ k ∈ Finset.range (completed n t), birthPredictableCov M.toSamplerData n k f g ω) /
          population n|}) atTop (𝓝 0) := by
  apply record_concentration_transfer M (fluidRecordPath M hH) (fluidRecordPath_concentration M hH)
  intro row hr ω hp hinj
  have hc := tendstoUniformly_birthPredictableCov_of_fluidRecordPath M hH row hr ω hp hinj f g
  have hs := tendstoUniformly_birthBracket_of_fluidRecordPath M hH row hr ω hp hinj f g
  filter_upwards [Metric.tendstoUniformly_iff.mp hc ε hε, Metric.tendstoUniformly_iff.mp hs ε hε]
    with i hi hj
  rintro ⟨t, h | h⟩
  · exact (not_lt_of_ge h) (hi t)
  · exact (not_lt_of_ge h) (hj t)

end NestedSampling
