module

public import ParticleGateBall
public import ParticleGateBalance
public import ParticleMenuBridge
public import ParticleMenuSpreadGeometry

/-! # Uniform movement across the two-peak gap

The comparison holds for each fixed shape and each starting point.
It concerns a single proposal into the opposite component of the
deterministic score-four cut. Acceptance at the random rank cut and
survival of a mode are separate questions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview
namespace Gate
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]
  {x y : E → ℝ} (hx : Measurable x) (hy : Measurable y)

/-- Every set retains at least a quarter of its original proposal mass. -/
theorem quadratic_kernel_lower (p : Shape) (a : E) :
    ENNReal.ofReal (1/4) • K a ≤
      kernel K ((quadratic hx hy).prob p) ((quadratic hx hy).section_measurable p) a := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,← setLIntegral_const,kernel_apply_set _ _ _ _ hs]
  refine le_trans ?_ le_self_add
  exact lintegral_mono fun b =>
    ENNReal.ofReal_le_ofReal (chance_bounds p (x a - x b) (y a - y b)).1

/-- The upper comparison applies off the diagonal because rejected mass
returns to the starting point. -/
theorem quadratic_kernel_upper (p : Shape) (a : E) {s : Set E} (hs : MeasurableSet s)
    (ha : a ∉ s) :
    kernel K ((quadratic hx hy).prob p) ((quadratic hx hy).section_measurable p) a s ≤
      ENNReal.ofReal (7/8) * K a s := by
  rw [kernel_apply_set _ _ _ _ hs,indicator_of_notMem ha,add_zero,← setLIntegral_const]
  exact lintegral_mono fun b =>
    ENNReal.ofReal_le_ofReal (chance_bounds p (x a - x b) (y a - y b)).2.le

end Gate
namespace TwinPeaks
open Gate Menu
variable {x y : ℝ → ℝ}

/-- Either core can reach the opposite component in a single attempt
with a lower bound independent of the two feature maps and the fit. -/
theorem quadratic_bridge (hx : Measurable x) (hy : Measurable y) (p : Shape) {a : ℝ}
    (ha : a ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    kernel (intervalWalk (1/2)) ((quadratic hx hy).prob p)
        ((quadratic hx hy).section_measurable p) a
        ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a) ∈
      Icc (ENNReal.ofReal (1/8)) (ENNReal.ofReal (7/16)) := by
  let s := {b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a
  have hs : MeasurableSet s ∧ a ∉ s ∧ intervalWalk (1/2) a s = 2⁻¹ := by
    unfold s
    rcases ha with h | h
    · rw [Bridge.other_high (Bridge.core_subset_high h)]
      exact ⟨measurableSet_Ioo,fun hb => by linarith [hb.1,h.2],Bridge.half_core_low h⟩
    · rw [Bridge.other_low h]
      exact ⟨measurableSet_Ioo,fun hb => by linarith [hb.2,h.1],Bridge.half_low_high h⟩
  have h₁ := quadratic_kernel_lower (intervalWalk (1/2)) hx hy p a s
  have h₂ := quadratic_kernel_upper (intervalWalk (1/2)) hx hy p a hs.1 hs.2.1
  rw [Measure.smul_apply,smul_eq_mul,hs.2.2] at h₁
  rw [hs.2.2] at h₂
  have he (c : ℝ) (hc : 0 ≤ c) : ENNReal.ofReal c * 2⁻¹ = ENNReal.ofReal (c/2) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hc, ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [he _ (by norm_num),show (1/4:ℝ)/2 = 1/8 by norm_num] at h₁
  rw [he _ (by norm_num),show (7/8:ℝ)/2 = 7/16 by norm_num] at h₂
  exact ⟨h₁,h₂⟩

private theorem half_flux (G : FilterFamily ℝ 3) (p : Shape) {a b : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (ha : a ∉ s) (hb : b ∈ s)
    (hw : intervalWalk (1/2) a = (2⁻¹ : ENNReal) • Measure.dirac b +
      (2⁻¹ : ENNReal) • Measure.dirac a) :
    kernel (intervalWalk (1/2)) (G.prob p)
      (G.section_measurable p) a s =
      ENNReal.ofReal ((G.prob p a b : ℝ) / 2) := by
  rw [kernel_apply_set _ _ _ _ hs,indicator_of_notMem ha,add_zero,← lintegral_indicator hs,
    hw,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,lintegral_dirac,
    lintegral_dirac,indicator_of_mem hb,indicator_of_notMem ha,smul_zero,add_zero,smul_eq_mul,
    div_eq_mul_inv,ENNReal.ofReal_mul (G.prob p a b).2.1,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num [mul_comm]

private theorem bridge_formula (G : FilterFamily ℝ 3) (p : Shape) (w : ℝ → ℝ → Mix.Weight)
    (hG : ∀ a b, G.prob p a b = w (feature a - feature b) (score a - score b))
    {a : ℝ} (ha : a ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    kernel (intervalWalk (1/2)) (G.prob p) (G.section_measurable p) a
      ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a) =
      ENNReal.ofReal ((w (-(1/2)) 1 : ℝ) / 2) := by
  rcases ha with h | h
  · obtain ⟨hp,hm⟩ := Bridge.step_half_core h
    have hb : a + 1/2 ∈ Ioo (5/8:ℝ) (7/8) := ⟨by linarith [h.1],by linarith [h.2]⟩
    rw [Bridge.other_high (Bridge.core_subset_high h),half_flux G p measurableSet_Ioo
      (fun he => by linarith [he.1,h.2]) hb (by rw [intervalWalk_apply,hp,hm]),
      hG, feature_of_mem (show a ∈ Icc (0:ℝ) 1 from
        ⟨by linarith [h.1],by linarith [h.2]⟩),
      feature_of_mem (show a + 1/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hb.1],by linarith [hb.2]⟩),
      Bridge.score_shift h,sub_sub_cancel,show a - (a + 1/2) = -(1/2) by ring]
  · obtain ⟨hp,hm⟩ := Bridge.step_half_low h
    have hb := Bridge.core_subset_high (Bridge.low_sub_mem h)
    rw [Bridge.other_low h,half_flux G p measurableSet_Ioo
      (fun he => by linarith [he.2,h.1]) hb (by rw [intervalWalk_apply,hp,hm,add_comm]),
      G.symm,hG,
      feature_of_mem (show a - 1/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hb.1],by linarith [hb.2]⟩),
      feature_of_mem (show a ∈ Icc (0:ℝ) 1 from ⟨by linarith [h.1],by linarith [h.2]⟩),
      Bridge.score_shift_low h,add_sub_cancel_left,show a - 1/2 - a = -(1/2) by ring]

/-- For the physical position and the score, the displacement is
(-1/2,1) up to an overall sign. Both cores have the same bridge probability. -/
theorem quadratic_bridge_exact (p : Shape) {a : ℝ}
    (ha : a ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    kernel (intervalWalk (1/2)) ((quadratic measurable_feature measurable_score).prob p)
      ((quadratic measurable_feature measurable_score).section_measurable p) a
      ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a) =
      ENNReal.ofReal ((chance p (-(1/2)) 1 : ℝ) / 2) := by
  exact bridge_formula _ p (chance p) (quadratic_apply measurable_feature measurable_score p) ha

/-- With exactly the same position and score, every realized ball filter
excludes this displacement, since its squared length is 5/4. -/
theorem ball_bridge_zero {m : Fin 5 → ℝ} (hm : Valid m) {τ : ℝ} (hτ : 0 < τ) {a : ℝ}
    (ha : a ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    kernel (intervalWalk (1/2)) ((ball measurable_feature measurable_score).prob (shape hτ m))
      ((ball measurable_feature measurable_score).section_measurable (shape hτ m)) a
      ({b | 4 < score b} \ connectedComponentIn {b | 4 < score b} a) = 0 := by
  rw [bridge_formula _ _ (ballChance (shape hτ m))
    (ball_apply measurable_feature measurable_score _) ha]
  have hn := mt (hm.ball_bounds hτ (-(1/2)) 1).2 (by norm_num)
  exact ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) (by norm_num))

end TwinPeaks
end ParticleReview
