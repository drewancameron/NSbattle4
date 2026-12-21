module

public import ParticleE2Peak
public import ParticleSupportedEquation
public import RefreshBackwardGaussian

/-! # E2. The response along paths of rejected proposals

The holding probability varies with log mass. Its integral gives a scalar
primitive for each starting point. The outer indicator uses only the terminal
cut, since every earlier cut contains the terminal set. The holding
probability still uses the current cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview

variable {d : ℕ} (M : Model d) {s b : ℝ}

theorem measurable_rareResponse (s b : ℝ) : Measurable (rareResponse M s b) := by
  have hi : Measurable (fun y => ∫ v in Ioo s b, rareHolding M v y) :=
    (measurable_rareHolding M).stronglyMeasurable.integral_prod_left'.measurable
  exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    (Real.measurable_exp.comp hi) measurable_const

theorem rareResponse_mem_Icc (hsb : s ≤ b) (x : Point d) :
    rareResponse M s b x ∈ Icc 0 (Real.exp (b-s)) := by
  unfold rareResponse cutTest
  split
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
    have h := norm_setIntegral_le_of_norm_le_const (f := fun v => rareHolding M v x)
      (C := (1 : ℝ)) (μ := volume) (s := Ioo s b) measure_Ioo_lt_top
      (fun v _ => by rw [Real.norm_eq_abs, abs_of_nonneg (rareHolding_mem_Icc M v x).1]
                     exact (rareHolding_mem_Icc M v x).2)
    rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le hsb, one_mul] at h
    exact (le_abs_self _).trans h
  · exact ⟨le_rfl, (Real.exp_pos _).le⟩

private theorem exp_primitive {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hsb : s ≤ b) :
    let E v := Real.exp (∫ w in Ioo v b, ρ w)
    IntegrableOn (fun v => ρ v * E v) (Ioo s b) ∧
      E s = 1 + ∫ v in Ioo s b, ρ v * E v := by
  intro E
  let F v := Real.exp (∫ w in v..b, ρ w)
  have he (v : ℝ) (hv : v ≤ b) : F v = E v := by
    simp only [F,E,intervalIntegral.integral_of_le hv,integral_Ioc_eq_integral_Ioo]
  have hd (v : ℝ) : HasDerivAt F (F v * -ρ v) v :=
    (intervalIntegral.integral_hasDerivAt_left (hρ.intervalIntegrable v b)
      hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hρ.continuousAt).exp
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hI := (hρ.mul hc).intervalIntegrable (μ := volume) s b
  have h : EqOn (fun v => ρ v * F v) (fun v => ρ v * E v) (Ioo s b) :=
    fun v hv => congrArg (ρ v * ·) (he v hv.2.le)
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioo_of_le hsb).mp hI).congr_fun h
    measurableSet_Ioo, ?_⟩
  have hi : (∫ v in s..b, ρ v * F v) = -F b - -F s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => -F v) _ hI
    intro v _
    change HasDerivAt (-F) (ρ v * F v) v
    rw [show ρ v * F v = -(F v * -ρ v) by ring]
    exact (hd v).neg
  rw [intervalIntegral.integral_of_le hsb,integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h,he s hsb,show F b = 1 by simp [F]] at hi
  linarith

/-- The first-time equation with only the all-rejection part of the walk. -/
theorem rareResponse_eq_first (hsb : s ≤ b) (x : Point d) :
    IntegrableOn (fun v => rareHolding M v x * rareResponse M v b x) (Ioo s b) ∧
    rareResponse M s b x = cutTest M (r b) (fun _ => 1) x +
      ∫ v in Ioo s b, rareHolding M v x * rareResponse M v b x := by
  by_cases hx : M.mass x < r b
  · have hc : Continuous (fun v => rareHolding M v x) := by
      have hp : Continuous (fun v : ℝ => (v, x)) := continuous_id.prodMk continuous_const
      have h := (continuous_rareHolding M).comp hp
      simpa only [Function.comp_def,Function.uncurry_apply_pair] using h
    simp only [rareResponse,cutTest,hx,ite_true]
    exact exp_primitive hc hsb
  · simp [rareResponse,cutTest,hx]

private theorem clock_test (b : ℝ) :
    let f := cutTest M (r b) (fun _ => 1)
    Measurable f ∧ (∀ x, r b ≤ M.mass x → f x = 0) ∧ (∀ x, |f x| ≤ 1) := by
  refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    measurable_const measurable_const,fun x hx => by simp [cutTest,hx.not_gt],?_⟩
  intro x
  simp only [cutTest]
  split <;> simp

theorem rareClock_eq_refresh (s b : ℝ) :
    rareClock M s b = refreshBackward M (RefreshSchedule.gaussian M).moves s b
      (cutTest M (r b) (fun _ => 1)) := by
  obtain ⟨hm,_,hb⟩ := clock_test M b
  rw [RefreshSchedule.gaussian_moves,refreshBackward_gaussian_eq_backward M _ _ _ hm hb]
  rfl

theorem abs_rareClock_le (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    |rareClock M s b x| ≤ Real.exp (b-s) := by
  obtain ⟨_,hz,hb⟩ := clock_test M b
  rw [rareClock_eq_refresh]
  exact (abs_backward_supported_le (.gaussian M) hs hsb hz hb x).trans_eq (one_mul _)

theorem measurable_rareClock (hs : 0 ≤ s) (hsb : s ≤ b) :
    Measurable (rareClock M s b) := by
  obtain ⟨hm,hz,_⟩ := clock_test M b
  rw [rareClock_eq_refresh,backward_supported _ hs hsb hz]
  exact Measurable.tsum (measurable_supportedTerm (.gaussian M) s b hm)

/-- Gaussian specialization of the supported equation at the lower time. -/
theorem rareClock_eq_first (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    IntegrableOn (fun v => supportedStep (.gaussian M) v (rareClock M v b) x) (Ioo s b) ∧
    rareClock M s b x = cutTest M (r b) (fun _ => 1) x +
      ∫ v in Ioo s b, supportedStep (.gaussian M) v (rareClock M v b) x := by
  obtain ⟨hm,hz,hb⟩ := clock_test M b
  simp only [rareClock_eq_refresh]
  exact ⟨integrableOn_backward_supported _ hs hz hm hb x,
    backward_supported_eq_first _ hs hsb hz hm hb x⟩

end ParticleReview
