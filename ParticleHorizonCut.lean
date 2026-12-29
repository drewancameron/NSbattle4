module

public import ParticleHorizonRecord
public import ParticleHorizonRangeRate

/-! # The physical relative cutoff and log clock on growing intervals

Use the pathwise clipped rank estimate on a single constant leaf.
The exceptional set controls the actual relative displacement and
the log clock at every real time in the interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- A small relative mass error controls the log without a late-time loss. -/
private theorem clock_relative {q t ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|) :
    min ε 1 / 2 ≤ min (exp t * |q - r t|) 1 := by
  have hr : 0 < r t := exp_pos _
  have he : exp t * |q - r t| = |q / r t - 1| := by
    rw [← abs_of_pos (exp_pos t), ← abs_mul, mul_sub, div_eq_mul_inv]
    simp [r,exp_neg,mul_comm,(exp_pos t).ne']
  rw [he]
  apply le_min _ (by linarith [min_le_right ε 1])
  by_contra! hs
  let x := q / r t
  have h₁ : |x - 1| < 1/2 := hs.trans_le (by linarith [min_le_right ε 1])
  have h₂ : |x - 1| < ε/2 := hs.trans_le (by linarith [min_le_left ε 1])
  have hx : 1/2 < x := by linarith only [(abs_lt.mp h₁).1]
  have hx' : 0 < x := by linarith
  have hq : 0 < q := (div_pos_iff_of_pos_right hr).mp hx'
  have hclock : |-log q - t| < ε := by
    have hc : -log q - t = -log x := by
      unfold x
      rw [log_div hq.ne' hr.ne',r,log_exp]
      ring
    rw [hc,abs_neg,abs_lt]
    have hi := log_le_sub_one_of_pos (inv_pos.mpr hx')
    rw [log_inv,inv_eq_one_div,div_sub_one hx'.ne'] at hi
    have hu : (1 - x) / x < ε := (div_lt_iff₀ hx').mpr (by
      linarith only [(abs_lt.mp h₂).1,mul_lt_mul_of_pos_left hx hε])
    exact ⟨by linarith,by linarith [(abs_lt.mp h₂).2,log_le_sub_one_of_pos hx']⟩
  exact h.elim (fun hh => (show |x-1| < ε by linarith).not_ge hh) hclock.not_ge

/-- A common bound for all horizons and accuracies. Both errors in the
event are untruncated. The mass in the logarithm includes every tie. -/
theorem relative_cutoff_bound (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H → ∀ n : ℕ, ∀ {ε : ℝ}, 0 < ε →
      (runLaw M.toSamplerData n).real {ω | ∃ t ∈ Icc 0 H,
        let q := S.currentMass n ω (completed n t)
        ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|} ≤
      (A * exp (recordExponent M * H) / (sqrt (population n) * min ε 1))^p := by
  obtain ⟨K,hK,hh⟩ := horizon_word S (m := 1) hrev p hp
  refine ⟨16*K,by positivity,?_⟩
  intro H hH n ε hε
  let G := fun (_ : Fin 1) (_ : Point d) => (1:ℝ)
  have hm (i) : Measurable (G i) := measurable_const
  have hb (i x) : |G i x| ≤ 1 := abs_one.le
  let U := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord G 1 n ω t
  let μ := runLaw M.toSamplerData n
  let v := sqrt (population n) * min ε 1
  have hv : 0 < v := by unfold v population; positivity
  obtain ⟨hu,hl⟩ := hh hH G hm hb 1 n
  have hU : MemLp U p μ := hu
  have ha : lpNorm U p μ ≤ K * exp (recordExponent M * H) * 4 := by
    norm_num at hl
    exact hl
  have hpow := pow_le_pow_left₀ lpNorm_nonneg ha p
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hU.aestronglyMeasurable,
    ENNReal.toReal_natCast] at hpow
  simp only [Real.rpow_natCast] at hpow
  rw [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'] at hpow
  rw [show 16 * K * exp (recordExponent M * H) / (sqrt (population n) * min ε 1) =
    K * exp (recordExponent M * H) * 4 / (v / 4) by unfold v; ring,
    div_pow,le_div_iff₀ (by positivity),mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (U ω)) p)
      (hU.integrable_norm_pow hp.ne') ((v/4)^p)).trans hpow)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨t,ht,he⟩
  have hd : S.strictCutError n ω t ≤ S.wordOrbitRecord G 1 n ω t := by
    apply ciSup_le
    intro a
    exact S.le_wordOrbitRecord hm hb ω ht.1 (⟨0,[.cut a],le_rfl⟩ : WordOrbitIndex 1 1)
  have hu' : S.wordOrbitRecord G 1 n ω t ≤ U ω :=
    le_ciSup (f := fun t : ClockInterval H => S.wordOrbitRecord G 1 n ω t)
      ⟨_,forall_mem_range.mpr fun u => (S.wordOrbitRecord_bounds hm hb 1 n ω u.2).2⟩ ⟨t,ht⟩
  have hb' := (mul_le_mul_of_nonneg_left (clock_relative hε he)
    (sqrt_nonneg (population n))).trans (clipped_relative_cutoff S n ω ht.1)
  have hout : v/4 ≤ U ω := by unfold v; linarith only [hb',hd,hu']
  exact pow_le_pow_left₀ (by positivity : 0 ≤ v/4) (hout.trans (le_abs_self _)) p

variable {H : ℕ → ℝ} {ε : ℝ}

/-- Both suprema vanish in probability when the exponential cost is
small relative to the square root of population. -/
theorem relative_cutoff_horizon (hrev : S.Reversible) (hH : ∀ n, 0 ≤ H n)
    (hr : Tendsto (fun n => exp (recordExponent M * H n) / sqrt (population n)) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ t ∈ Icc 0 (H n),
      let q := S.currentMass n ω (completed n t)
      ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|}) atTop (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := relative_cutoff_bound S hrev 1 one_pos
  simp only [pow_one] at ha
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ha (hH n) n hε)
  simpa only [mul_zero,zero_div,mul_div_assoc',div_div] using (hr.const_mul A).div_const (min ε 1)

/-- In particular one can observe the current maximum through c log N. -/
theorem relative_cutoff_log (hrev : S.Reversible) {c : ℝ} (hc : 0 ≤ c)
    (hsmall : c < 1 / (2 * recordExponent M)) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ t ∈ Icc 0 (c * log (population n)),
      let q := S.currentMass n ω (completed n t)
      ε ≤ |q / r t - 1| ∨ ε ≤ |-log q - t|}) atTop (𝓝 0) := by
  apply relative_cutoff_horizon S hrev _ _ hε
  · intro n
    exact mul_nonneg hc (log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]))
  · exact exp_horizon_log (recordExponent_pos M) hsmall (Eventually.of_forall fun _ => le_rfl)

end ParticleReview.Shrinking
