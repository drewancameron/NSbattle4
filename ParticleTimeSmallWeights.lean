module

public import ParticleTimeSmallScale
public import ParticleTimeMatch

/-! # Common rescaling for the two contributions below the mesh

On the root-population scale the peak term has multiplier J. If J diverges,
use the scale of the peak term, with Gaussian multiplier 1/J. The fitted
mass may vary relative to the physical ratio, with limit Z. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

/-- Keep the exact crossing and the same positive scale on both laws. -/
theorem small_sampling (hx : M.V x = 0) (h : Regime M δ t)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hj : Tendsto (occupancyTimeRatio M δ) atTop atTop ∨
      ∃ j, Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j)) :
    ∃ (s : ℕ → ℝ) (j k : ℝ), (∀ n, 0 < s n) ∧ (0 < j ∨ 0 < k) ∧
      Tendsto (fun n => s n / occupancyScale n (δ n)^peakExponent M) atTop (𝓝 j) ∧
      Tendsto (fun n => s n * ((population n)^peakExponent M / Real.sqrt (population n)))
        atTop (𝓝 k) ∧
      TendstoInDistribution (fun n ω => s n * error M δ t n ω) atTop
        (fun z => j * z.1 + k * z.2 / M.evidence) (runLaw M.toSamplerData)
        (fineJointLaw M x (meshPeakCoefficient M x) (peakExponent M)) := by
  have hn (n) : 0 < population n := by unfold population; positivity
  have hs (n) := occupancyScale_pos n (δ n)
  rcases hj with hj | ⟨j,hj⟩
  · refine ⟨fun n => occupancyScale n (δ n)^peakExponent M,1,0,
      fun n => Real.rpow_pos_of_pos (hs n) _,Or.inl one_pos,?_,?_,?_⟩
    · exact tendsto_const_nhds.congr fun n =>
        (div_self (Real.rpow_pos_of_pos (hs n) _).ne').symm
    · refine hj.inv_tendsto_atTop.congr fun n => ?_
      change (occupancyTimeRatio M δ n)⁻¹ = _
      rw [occupancyTimeRatio,inv_div,Real.mul_rpow (hn n).le (hs n).le]
      ring
    · have ht := submesh_time_inverse_law M hx h.1 hr h.2.2.1 hj.inv_tendsto_atTop
      refine ht.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
      · dsimp only [error]
        rw [Real.mul_rpow (hn n).le (hs n).le]
        ring
      · simp only [one_mul]
  · refine ⟨fun n => Real.sqrt (population n) / (population n)^peakExponent M,j,1,
      fun n => div_pos (Real.sqrt_pos.mpr (hn n)) (Real.rpow_pos_of_pos (hn n) _),
      Or.inr one_pos,?_,?_,?_⟩
    · exact hj.congr fun n => by
        rw [occupancyTimeRatio,Real.mul_rpow (hn n).le (hs n).le,div_div]
    · refine tendsto_const_nhds.congr fun n => ?_
      have hn' := hn n
      field_simp
    · have ht := submesh_time_law M hx h.1 hr h.2.2.1 hj
      refine ht.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun z => ?_)
      · dsimp only [error]
        rw [← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hn n) _).ne']
      · simp only [one_mul]

private theorem small_center {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    (hz : Tendsto u atTop (𝓝 0)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => smallScale (u n)^p * (u n)^p) atTop (𝓝 0) := by
  have hz' : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hu⟩
  have h := (hz.sub ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hz')
    ).rpow_const (p := p) (Or.inr hp.le)
  rw [sub_zero,Real.zero_rpow hp.ne'] at h
  refine h.congr' ?_
  filter_upwards [hz.eventually_le_const one_pos] with n hn
  have hh := neg_nonneg.mpr (Real.log_nonpos (hu n).le hn)
  rw [← Real.mul_rpow (smallScale_pos _).le (hu n).le]
  simp only [Function.comp_apply,Real.rpow_one,smallScale,one_div,Real.log_inv,max_eq_right hh]
  congr 1
  ring

/-- The fitted power is centered at its own mass even when the physical
ratio vanishes. The resulting deterministic shift tends to zero. -/
theorem small_fit_scale (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    {s : ℕ → ℝ} {j : ℝ} (hj : Tendsto (fun n => s n / occupancyScale n (δ n)^peakExponent M)
      atTop (𝓝 j)) (u : ℕ → Ioi (0:ℝ)) (v : ℕ → ℝ)
    (hu : Tendsto (fun n => (u n).val / (population n * δ n)) atTop (𝓝 M.evidence))
    (hv : Tendsto v atTop (𝓝 (Real.log (meshPeakCoefficient M x)))) :
    Tendsto (fun n => (u n).val) atTop (𝓝 0) ∧
    Tendsto (fun n => s n / smallScale (u n).val^peakExponent M * Real.exp (v n))
      atTop (𝓝 (j * meshPeakCoefficient M x)) ∧
    Tendsto (fun n => -(s n * Real.exp (v n) * ((u n).val^peakExponent M / (peakExponent M + 1))))
      atTop (𝓝 0) := by
  have hrp (n) : 0 < population n * δ n := mul_pos (by unfold population; positivity) (hδ n)
  have hz : Tendsto (fun n => (u n).val) atTop (𝓝 0) := by
    have hz := hu.mul hr
    rw [mul_zero] at hz
    exact hz.congr fun n => div_mul_cancel₀ _ (hrp n).ne'
  have he : 0 < M.evidence := by simpa only [one_mul] using meshMass_pos M one_pos
  have hm := (smallScale_ratio (fun n => (u n).property) hrp hr he hu).rpow_const
    (p := peakExponent M) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hm
  have hf := (hj.div hm one_ne_zero).mul ((Real.continuous_exp.tendsto _).comp hv)
  rw [div_one,Real.exp_log (meshPeakCoefficient_pos M x)] at hf
  have ha : Tendsto (fun n => s n / smallScale (u n).val^peakExponent M * Real.exp (v n))
      atTop (𝓝 (j * meshPeakCoefficient M x)) := by
    refine hf.congr fun n => ?_
    change s n / occupancyScale n (δ n)^peakExponent M /
      (smallScale (u n).val / occupancyScale n (δ n))^peakExponent M * Real.exp (v n) = _
    rw [Real.div_rpow (smallScale_pos _).le (occupancyScale_pos ..).le,
      div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (occupancyScale_pos ..) _).ne']
  refine ⟨hz,ha,?_⟩
  have hb := ((ha.mul (small_center (fun n => (u n).property) hz
    (peakExponent_pos M))).div_const (peakExponent M + 1)).neg
  rw [mul_zero,zero_div,neg_zero] at hb
  refine hb.congr fun n => ?_
  have hS := smallScale_pos (u n).val
  field_simp

end ParticleReview.Shrinking.TimeClosure
