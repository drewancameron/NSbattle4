module

public import ParticleScaleGeometry
public import EvidenceLikelihoodVariance

/-! # Likelihood deficit on either side of a late mass cut

The quadratic potential bounds and the two ball inclusions give the
exponent 2b/d. Points exactly on the cut satisfy the exterior bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def peakExponent : ℝ := 2 * M.b / (d : ℝ)

theorem peakExponent_pos : 0 < peakExponent M :=
  div_pos (mul_pos two_pos M.b_pos) (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim))

private theorem quadratic_power {c : ℝ} (hc : 0 < c) (s : ℝ) :
    (c * exp (-s / (d:ℝ))^2) ^ M.b = c ^ M.b * exp (-(peakExponent M * s)) := by
  rw [Real.mul_rpow hc.le (sq_nonneg _),← Real.exp_nat_mul,← Real.exp_mul]
  unfold peakExponent
  push_cast
  ring_nf

private theorem half_deficit {z : ℝ} (hz : 0 ≤ z) (h : z ≤ 1) :
    exp (-z) ≤ 1 - z / 2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm (1-z/2)]
  have hh : 0 ≤ 1-z/2 := by linarith
  exact le_trans (show 1 ≤ (z+1)*(1-z/2) by nlinarith)
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hh)

/-- The best likelihood outside a small mass cut has a deficit of at
least a constant times the mass to the power 2b/d. Inside the cut the
same quantity bounds the deficit from above, with another constant. -/
theorem peak_deficit_bounds :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ s : ℝ in atTop,
      (∀ x, r s ≤ M.mass x → M.likelihood x ≤ 1 - a * exp (-(peakExponent M * s))) ∧
      (∀ x, M.mass x < r s → 1 - M.likelihood x ≤ A * exp (-(peakExponent M * s))) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨c,C,hc,hC,hball⟩ := scaleBalls M hm
  obtain ⟨B,ε,hB,hε,hupper⟩ := scalePotential_upper M hm
  let L := M.hessianLowerBound / 2 * c^2 / 2
  let U := B * C^2 / 2
  have hL : 0 < L := by unfold L; have := M.hessianLowerBound_pos; positivity
  have hU : 0 < U := by unfold U; positivity
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hl : Tendsto (fun s : ℝ => L ^ M.b * exp (-(peakExponent M * s))) atTop (𝓝 0) := by
    simpa using! (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (peakExponent_pos M))).const_mul (L^M.b)
  have hu : Tendsto (fun s : ℝ => C * exp (-s / (d:ℝ))) atTop (𝓝 0) := by
    simpa using! (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.atBot_div_const hd)).const_mul C
  refine ⟨L ^ M.b / 2,U ^ M.b,by positivity,by positivity,?_⟩
  filter_upwards [hball,hl.eventually_lt_const one_pos,hu.eventually_lt_const hε]
    with s hs hl' hu'
  let z := exp (-s / (d:ℝ))
  constructor
  · intro x hx
    have hr : c*z ≤ ‖x-m‖ := by
      rw [← dist_eq_norm]
      exact le_of_not_gt fun h => hx.not_gt (hs.1 (mem_ball.mpr h))
    have he : L*z^2 ≤ M.V x/2 := by
      unfold L
      have hp := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold z; positivity) hr 2)
        (half_pos M.hessianLowerBound_pos).le).trans (M.potential_quadratic_lowerBound hm x)
      rw [mul_pow] at hp
      linarith only [hp]
    have hq := Real.rpow_le_rpow (by unfold z; positivity) he M.b_pos.le
    unfold z at hq
    rw [quadratic_power M hL] at hq
    apply (Real.exp_le_exp.mpr (neg_le_neg hq)).trans
    exact (half_deficit (by positivity) hl'.le).trans_eq (by ring)
  · intro x hx
    have hr : ‖x-m‖ ≤ C*z := by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp (hs.2 hx)
    have he : M.V x/2 ≤ U*z^2 := by
      have hp := (hupper x (hr.trans_lt hu')).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hr 2) hB.le)
      rw [mul_pow] at hp
      unfold U
      linarith only [hp]
    have hq := Real.rpow_le_rpow (div_nonneg (M.V_nonneg x) (by norm_num)) he M.b_pos.le
    unfold z at hq
    rw [quadratic_power M hU] at hq
    unfold Model.likelihood
    linarith only [hq,Real.add_one_le_exp (-((M.V x / 2)^M.b))]

theorem fluid_deficit_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ s : ℝ in atTop,
      0 ≤ 1 - fluidLiveMean M s M.likelihood ∧
      1 - fluidLiveMean M s M.likelihood ≤ A * exp (-(peakExponent M * s)) := by
  obtain ⟨_,A,_,hA,h⟩ := peak_deficit_bounds M
  refine ⟨A,hA,?_⟩
  filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with s hs hs'
  let := trimmedLaw_probability M hs'
  have hi : Integrable M.likelihood (trimmedLaw M s) :=
    .of_bound M.toSamplerData.likelihood_measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  have hcut : ∀ᵐ x ∂trimmedLaw M s, M.mass x < r s :=
    (ae_restrict_mem (measurableSet_lt M.measurable_mass measurable_const)).filter_mono
      (Measure.ae_smul_measure_le _)
  rw [← integral_trimmedLaw]
  constructor
  · refine sub_nonneg.mpr ((integral_mono hi (integrable_const 1) M.likelihood_le_one).trans_eq ?_)
    simp
  · let a := A * exp (-(peakExponent M * s))
    have hh : (∫ _ : Point d, 1 - a ∂trimmedLaw M s) ≤
        ∫ x, M.likelihood x ∂trimmedLaw M s :=
      integral_mono_ae (integrable_const _) hi (hcut.mono fun x hx =>
        sub_le_comm.mp (hs.2 x hx))
    simp only [integral_const,probReal_univ,one_smul] at hh
    exact sub_le_comm.mp hh

end ParticleReview.Shrinking
