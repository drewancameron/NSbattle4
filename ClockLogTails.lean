module

public import CutoffFluctuationMoment
public import HistoricalHigherMoments
public import CutoffDynamics
public import RecordDomination

/-! # Terminal mass and log-clock tails for the physical sampler (G5.47) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d : ℕ} {H : ℝ}

/-- The closed cut includes an entire tied shell. Reaching the current
maximum is equivalent to collecting one unit of historical mass. -/
theorem runLaw_real_currentMass_le_growth (M : Model d) (n k : ℕ)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | currentMass M n ω k ≤ a} ≤
      (1 + (2 : ℝ)^M.T / (n+1))^k * a := by
  let s := M.mass ⁻¹' Iic a
  have hs : MeasurableSet s := M.measurable_mass measurableSet_Iic
  have hπ : M.prior.real s = a := by
    change M.prior.real (M.mass ⁻¹' Iic a) = _
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Iic, M.map_mass,
      ← measureReal_congr Iio_ae_eq_Iic, measureReal_def, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioo, min_eq_left ha.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]
  let f := s.indicator (1 : Point d → ℝ)
  have hf : Measurable f := measurable_one.indicator hs
  have hn : 0 ≤ f := indicator_nonneg fun _ _ => zero_le_one
  have hb (x) : |f x| ≤ 1 := by by_cases hx : x ∈ s <;> simp [f,hx]
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => recordMean_nonneg M n ω k hn)
    (integrable_recordMean M n k hf hb) 1
  rw [one_mul] at h
  have hmean := integral_recordMean_indicator_le M n k hs
  rw [hπ] at hmean
  apply le_trans _ (h.trans hmean)
  refine measureReal_mono ?_
  intro ω hω
  change 1 ≤ recordMean M n ω k f
  have he : f = fun x => if M.mass x ≤ a then 1 else 0 := by
    funext x
    by_cases hx : M.mass x ≤ a <;> simp [f,s,hx]
  rw [he]
  exact (one_le_recordMean_closedCut_iff M n ω k a).mpr hω

/-- G5.47 on every event through the ceiling of the horizon, with the
unconditional growth constant of the historical record. -/
theorem runLaw_real_currentMass_le (M : Model d) (n k : ℕ) (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | currentMass M n ω k ≤ a} ≤
      exp ((2 : ℝ)^M.T * (2*H+1)) * a :=
  (runLaw_real_currentMass_le_growth M n k ha).trans
    (mul_le_mul_of_nonneg_right (recordGrowth_le_horizon M n k hH hk) ha.1)

/-- G5.47 for the actual unscaled negative log at the last completed event. -/
theorem runLaw_real_currentClock_terminal_tail (M : Model d) (n : ℕ) (hH : 0 ≤ H)
    {y : ℝ} (hy : 0 ≤ y) :
    (runLaw M.toSamplerData n).real
      {ω | y < -log (currentMass M n ω (completed n H))} ≤
      min 1 (exp ((2 : ℝ)^M.T * (2*H+1)) * exp (-y)) := by
  apply le_min measureReal_le_one
  apply le_trans _ (runLaw_real_currentMass_le M n (completed n H) hH (Nat.floor_le_ceil _)
    (a := exp (-y)) ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩)
  refine measureReal_mono ?_
  intro ω hω
  let q := currentMass M n ω (completed n H)
  change q ≤ exp (-y)
  rcases (currentMass_bounds M n ω (completed n H)).1.eq_or_lt with h | h
  · exact h.ge.trans (exp_pos _).le
  · change y < -log q at hω
    exact ((log_lt_iff_lt_exp h).mp (show log q < -y by linarith)).le

/-- A shifted unit exponential tail bounds every positive integer Lᵖ norm.
The shift depends only on the horizon and the number of attempts. -/
theorem currentClock_terminal_moment_order (M : Model d) (n p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    let Y := fun ω => -log (currentMass M n ω (completed n H))
    MemLp Y p (runLaw M.toSamplerData n) ∧
      lpNorm Y p (runLaw M.toSamplerData n) ≤ (2:ℝ)^M.T * (2*H+1) + p := by
  intro Y
  let A := (2:ℝ)^M.T * (2*H+1)
  have ha : 0 ≤ A := by unfold A; positivity
  have hm : Measurable Y := (measurable_log.comp (measurable_currentMass M n _)).neg
  have hn (ω) : 0 ≤ Y ω := by
    obtain ⟨h₀,h₁⟩ := currentMass_bounds M n ω (completed n H)
    exact neg_nonneg.mpr (log_nonpos h₀ h₁)
  have ht (u : ℝ) (hu : 0 < u) :
      (runLaw M.toSamplerData n).real {ω | A + 1*u < Y ω} ≤ exp (-u) := by
    apply (runLaw_real_currentClock_terminal_tail M n hH
      (y := A + 1*u) (by positivity)).trans
    apply (min_le_right _ _).trans
    rw [← exp_add]
    exact le_of_eq (congrArg exp (show A + -(A + 1*u) = -u by ring))
  simpa only [one_mul] using lpNorm_le_add_mul_nat_of_exp_tail p hp hm hn ha zero_le_one ht

/-- The unscaled clock envelope needed on the Taylor complement in G5.50. -/
theorem currentClock_terminal_add_moment_order (M : Model d) (n p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    let Z := fun ω => -log (currentMass M n ω (completed n H)) + H
    MemLp Z p (runLaw M.toSamplerData n) ∧
      lpNorm Z p (runLaw M.toSamplerData n) ≤ (2:ℝ)^M.T * (2*H+1) + p + H := by
  obtain ⟨hm,hb⟩ := currentClock_terminal_moment_order M n p hp hH
  refine ⟨hm.add (memLp_const H),?_⟩
  apply (lpNorm_add_le (g := fun _ => H) hm (by exact_mod_cast hp : 1 ≤ (p : ENNReal))).trans
  exact add_le_add hb (by simp [Real.norm_eq_abs,abs_of_nonneg hH,hp.ne'])

end NestedSampling
