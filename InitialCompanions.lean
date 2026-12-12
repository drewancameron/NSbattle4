module

public import InitialClock

/-! # Initial cutoff and clock fluctuations on the singleton horizon -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

private theorem integral_pow_expMeasure {b : ℝ} (hb : 0 < b) (j : ℕ) :
    (∫ x : ℝ, x ^ j ∂expMeasure b) = j.factorial / b ^ j := by
  change (∫ x : ℝ, x ^ j ∂volume.withDensity (exponentialPDF b)) = _
  have hm : Measurable (exponentialPDF b) := (measurable_exponentialPDFReal b).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (x : ℝ) : (exponentialPDF b x).toReal • x ^ j =
      (Ici (0 : ℝ)).indicator (fun y => b * (y ^ j * Real.exp (-(b*y)))) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
        indicator_of_mem (s := Ici (0 : ℝ)) hx, smul_eq_mul]
      ring
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx), ENNReal.toReal_zero, zero_smul,
        indicator_of_notMem (s := Ici (0 : ℝ)) hx]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j : ℝ) + 1) (by positivity) hb
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, Real.rpow_add_one (ne_of_gt (by positivity))] at h
  simp only [Real.rpow_natCast] at h
  rw [h, div_pow, one_pow]
  field_simp

/-- The log clock of the maximum initial mass has all its moments
under the physical row law, with the exponential rate equal to its population. -/
theorem initial_currentClock_moment (M : Model d) (n j : ℕ) :
    Integrable (fun ω => (-Real.log (currentMass M n ω 0)) ^ j) (runLaw M.toSamplerData n) ∧
    (∫ ω, (-Real.log (currentMass M n ω 0)) ^ j ∂runLaw M.toSamplerData n) =
      j.factorial / population n ^ j := by
  have hp : 0 < population n := by unfold population; positivity
  have h := (hasLaw_currentClock_zero M n).integral_comp
    (f := fun x => x ^ j) (measurable_id.pow_const j).aestronglyMeasurable
  have he := h.trans (integral_pow_expMeasure hp j)
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (by positivity)), he⟩

private theorem supError_zero {Ω : Type*} (e : Ω → ℝ → ℝ) (ω : Ω) :
    supError 0 e ω = |e ω 0| := by
  let : Nonempty (ClockInterval 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
  unfold supError
  have eq (t : ClockInterval 0) : |e ω t| = |e ω 0| := by
    rw [le_antisymm t.2.2 t.2.1]
  simp only [eq, ciSup_const]

private theorem initial_error_bound (M : Model d) (n j : ℕ) (hj : j ≠ 0)
    (e : Noise M.toSamplerData n → ℝ → ℝ)
    (hm : Measurable (fun ω => e ω 0))
    (hb : ∀ᵐ ω ∂runLaw M.toSamplerData n,
      |e ω 0| ≤ Real.sqrt (population n) * (-Real.log (currentMass M n ω 0))) :
    Integrable (fun ω => supError 0 e ω ^ j) (runLaw M.toSamplerData n) ∧
      errorNorm (runLaw M.toSamplerData n) 0 j e ≤
        (j.factorial : ℝ) ^ ((j : ℝ)⁻¹) / Real.sqrt (population n) := by
  let N := population n
  let X (ω : Noise M.toSamplerData n) := -Real.log (currentMass M n ω 0)
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hS := Real.sqrt_pos.mpr hN
  have h := initial_currentClock_moment M n j
  have hi : Integrable (fun ω => (Real.sqrt N * X ω) ^ j) (runLaw M.toSamplerData n) := by
    simpa only [mul_pow] using h.1.const_mul (Real.sqrt N ^ j)
  have ha : ∀ᵐ ω ∂runLaw M.toSamplerData n, |e ω 0| ^ j ≤ (Real.sqrt N * X ω) ^ j := by
    filter_upwards [hb] with ω hω
    exact pow_le_pow_left₀ (abs_nonneg _) hω _
  have he : Integrable (fun ω => |e ω 0| ^ j) (runLaw M.toSamplerData n) :=
    hi.mono' ((continuous_abs.measurable.comp hm).pow_const _).aestronglyMeasurable (by simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using ha)
  refine ⟨by simpa only [supError_zero] using he, ?_⟩
  have hmoment := integral_mono_ae he hi ha
  simp only [mul_pow, integral_const_mul] at hmoment
  change (∫ ω, |e ω 0| ^ j ∂_) ≤ Real.sqrt N ^ j * (∫ ω, X ω ^ j ∂_) at hmoment
  rw [show (∫ ω, X ω ^ j ∂runLaw M.toSamplerData n) = _ from h.2] at hmoment
  have hscale : Real.sqrt N ^ j * (j.factorial / N ^ j) = j.factorial / Real.sqrt N ^ j := by
    conv_lhs => rhs; rhs; lhs; rw [← Real.mul_self_sqrt hN.le]
    rw [mul_pow]
    field_simp
  unfold errorNorm
  simp only [supError_zero]
  apply (Real.rpow_le_rpow (integral_nonneg (fun ω => pow_nonneg (abs_nonneg _) _))
    (hmoment.trans_eq hscale) (by positivity : 0 ≤ (j : ℝ)⁻¹)).trans_eq
  rw [Real.div_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast hS.le hj]

private theorem vanishes_initial_error (M : Model d)
    (e : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ)
    (hm : ∀ n, Measurable (fun ω => e n ω 0))
    (hb : ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      |e n ω 0| ≤ Real.sqrt (population n) * (-Real.log (currentMass M n ω 0))) :
    VanishesInL2 M 0 e := by
  have h := fun n => initial_error_bound M n 2 (by decide) (e n) (hm n) (hb n)
  refine ⟨fun n => (h n).1, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Filter.Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)) _)
    _ (fun n => (h n).2)
  intro n
  exact Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _

private theorem initial_live_eq_cut (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (i : Fin l) :
    fluctuation M F n ω 0 (.live i) = fluctuation M F n ω 0 (.cut i) := by
  simp [fluctuation, observation, centre, recordAt, recordMean, completed, r, cutTest, M.mass_lt_one, liveMean]

private theorem initial_cut_one (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) : fluctuation M F n ω 0 (.cut F.oneIndex) = 0 := by
  simp [fluctuation, observation, centre, F.one_eq, recordAt, recordMean, completed, r, cutTest,
    M.mass_lt_one, liveMean, fluidLiveMean, show (n : ℝ) + 2 ≠ 0 by positivity]

private theorem initial_fluctuation_control (M : Model d) (F : Tests M m l)
    (h : CutoffKind) (n : ℕ) :
    let Y := fun ω => fluctuation M F n ω 0
    let bound := fun ω => Real.sqrt (population n) * (-Real.log (currentMass M n ω 0))
    Measurable (fun ω => Y ω (massCoord h)) ∧ Measurable (fun ω => Y ω (clockCoord h)) ∧
    Measurable (fun ω => clockError M F h n ω 0) ∧
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      |Y ω (massCoord h)| ≤ bound ω ∧ |Y ω (clockCoord h)| ≤ bound ω ∧
      |clockError M F h n ω 0| ≤ bound ω := by
  have hm := measurable_currentMass_zero M n
  have hlog := (Real.measurable_log.comp hm).neg
  have hN := Real.sqrt_nonneg (population n)
  cases h <;> simp only [clockError, massCoord, clockCoord, fluctuation, observation,
    centre, completed, mul_zero, Nat.floor_zero, r, neg_zero, Real.exp_zero, sub_zero, div_one,
    revealedMass_zero, Real.log_one, sub_self, add_zero]
  · refine ⟨(hm.sub_const _).const_mul _, hlog.const_mul _,
      (hlog.const_mul _).add ((hm.sub_const _).const_mul _), ?_⟩
    filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
    let q := currentMass M n ω 0
    have hlin : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hω.1
    have hclock : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2)
    have hrem : 0 ≤ -Real.log q + (q-1) := by linarith
    change |Real.sqrt _ * (q-1)| ≤ _ ∧ |Real.sqrt _ * (-Real.log q)| ≤ _ ∧
      |Real.sqrt _ * (-Real.log q) + Real.sqrt _ * (q-1)| ≤ _
    rw [← mul_add, abs_mul, abs_of_nonneg hN, abs_of_nonpos (sub_nonpos.mpr hω.2),
      abs_mul, abs_of_nonneg hN, abs_of_nonneg hclock, abs_mul, abs_of_nonneg hN,
      abs_of_nonneg hrem]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hN, le_rfl,
      mul_le_mul_of_nonneg_left (by linarith [show q ≤ 1 from hω.2]) hN⟩
  · refine ⟨measurable_const, measurable_const, measurable_const, ?_⟩
    filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
    simpa using mul_nonpos_of_nonneg_of_nonpos hN (Real.log_nonpos hω.1.le hω.2)

/-- All live, cutoff, log-clock and Taylor companion estimates at the initial
event under the original row laws, for every admissible test family. -/
theorem companionEstimates_zero (M : Model d) (F : Tests M m l) : CompanionEstimates M F 0 := by
  constructor
  · intro i
    apply vanishes_initial_error
    · intro n
      simpa only [correctedCut, ite_true, initial_live_eq_cut, sub_self] using
        (measurable_const : Measurable (fun _ : Noise M.toSamplerData n => (0 : ℝ)))
    · intro n
      filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
      simpa only [correctedCut, ite_true, initial_live_eq_cut, sub_self, abs_zero] using
        mul_nonneg (Real.sqrt_nonneg _) (neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2))
  · intro h
    apply vanishes_initial_error
    · intro n
      simpa only [initial_cut_one, mul_zero, add_zero] using (initial_fluctuation_control M F h n).1
    · intro n
      filter_upwards [(initial_fluctuation_control M F h n).2.2.2] with ω hω
      simpa only [initial_cut_one, mul_zero, add_zero] using hω.1
  · intro h
    apply vanishes_initial_error
    · intro n
      simpa only [initial_cut_one, sub_zero] using (initial_fluctuation_control M F h n).2.1
    · intro n
      filter_upwards [(initial_fluctuation_control M F h n).2.2.2] with ω hω
      simpa only [initial_cut_one, sub_zero] using hω.2.1
  · intro h k hk
    have he (n : ℕ) := initial_error_bound M n (2*k) (by omega) (clockError M F h n)
      (initial_fluctuation_control M F h n).2.2.1
      ((initial_fluctuation_control M F h n).2.2.2.mono (fun _ hω => hω.2.2))
    exact ⟨fun n => (he n).1, _, by positivity, Eventually.of_forall (fun n => (he n).2)⟩

/-- Both initial current cutoff and log-clock errors vanish at fluctuation scale. -/
theorem initial_cutoff_clock_negligible (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |Real.sqrt (population n) * (currentMass M n ω 0 - 1)| ∨
      ε ≤ |Real.sqrt (population n) * (-Real.log (currentMass M n ω 0))|}) atTop (𝓝 0) := by
  have hS : Tendsto (fun n => Real.sqrt (population n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop)
  have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp (hS.const_mul_atTop_of_neg (neg_lt_zero.mpr hε)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => ENNReal.ofReal (Real.exp (-ε * Real.sqrt (population n))))
      atTop (𝓝 0) by simpa [Function.comp_def] using hlim) (fun _ => bot_le)
  intro n
  let N := population n
  let a := Real.exp (-ε / Real.sqrt N)
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have ha : a ∈ Icc 0 1 := ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hroot.le)⟩
  have hmass := runLaw_real_currentMass_zero_le M n ha
  have hupper := measure_mono_ae (μ := runLaw M.toSamplerData n) (t := {ω | currentMass M n ω 0 ≤ a})
    (s := {ω | ε ≤ |Real.sqrt N * (currentMass M n ω 0 - 1)| ∨
      ε ≤ |Real.sqrt N * (-Real.log (currentMass M n ω 0))|}) (by
      filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
      let q := currentMass M n ω 0
      have hlog : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hω.1
      have hneg : Real.log q ≤ 0 := Real.log_nonpos hω.1.le hω.2
      change (ε ≤ |Real.sqrt N * (q - 1)| ∨ ε ≤ |Real.sqrt N * (-Real.log q)|) → q ≤ a
      rw [abs_mul, abs_mul, abs_of_pos hroot, abs_of_nonpos (sub_nonpos.mpr hω.2),
        abs_of_nonneg (neg_nonneg.mpr hneg), ← Real.log_le_iff_le_exp hω.1, le_div_iff₀ hroot]
      rintro (h|h) <;> nlinarith [mul_le_mul_of_nonneg_left hlog hroot.le])
  apply hupper.trans_eq
  rw [← ofReal_measureReal (μ := runLaw M.toSamplerData n), hmass]
  congr 1
  dsimp [a]
  rw [← Real.exp_nat_mul]
  congr 1
  rw [show (↑(n+2) : ℝ) = N by simp [N, population]]
  change N * (-ε / Real.sqrt N) = -ε * Real.sqrt N
  field_simp
  nlinarith [Real.sq_sqrt hN.le]

end NestedSampling
