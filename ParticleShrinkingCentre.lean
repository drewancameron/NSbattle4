module

public import ParticleShrinkingIndex
public import ParticleShrinkingLive

/-! # The deterministic crossing as the tolerance tends to zero

The crossing fixes the remaining integral exactly. Its ratio to the
remaining mass tends to one by differentiation of the mass integral at
zero. Taking logarithms gives the constant correction to the crossing
time for any sequence of positive tolerances tending to zero. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem centre_identity {δ t : ℝ} (hδ : 0 < δ)
    (hc : (PositivePayoff.likelihood M).gapCentre M δ t = 0) :
    remainderCentre M t = δ * M.evidence / (1 + δ) := by
  change (1 + δ) * (r t * (remainderCentre M t / r t)) - δ * M.evidence = 0 at hc
  rw [mul_div_cancel₀ _ (show 0 < r t from Real.exp_pos _).ne', sub_eq_zero] at hc
  rw [eq_div_iff (show 0 < 1 + δ by positivity).ne', mul_comm]
  exact hc

/-- The average likelihood in the strict upper tail tends to its maximum. -/
theorem remainder_div_mass :
    Tendsto (fun s => remainderCentre M s / r s) atTop (𝓝 1) := by
  let F := fun x => ∫ a in (0 : ℝ)..x, M.likelihoodMass a
  have hf : HasDerivAt F (M.likelihoodMass 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (M.continuous_likelihoodMass.intervalIntegrable 0 0)
      M.continuous_likelihoodMass.aestronglyMeasurable.stronglyMeasurableAtFilter
      M.continuous_likelihoodMass.continuousAt
  have hr : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      Eventually.of_forall (fun _ => Real.exp_pos _)⟩
  rw [likelihoodMass_zero] at hf
  apply (hf.tendsto_slope_zero_right.comp hr).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply, F, zero_add, intervalIntegral.integral_same, sub_zero,
    smul_eq_mul, remainderCentre_eq_integral_mass M hs, div_eq_inv_mul]

variable {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n)
  (hc : ∀ n, (PositivePayoff.likelihood M).gapCentre M (δ n) (t n) = 0)
include hδ hd ht hc

theorem centre_atTop : Tendsto t atTop atTop := by
  have hr : Tendsto (fun n => remainderCentre M (t n)) atTop (𝓝 0) := by
    simp_rw [centre_identity M (hδ _) (hc _)]
    simpa using! (hd.mul_const M.evidence).div (hd.const_add 1) (by norm_num)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hr.eventually_lt_const (remainderCentre_pos M (le_max_left 0 b))] with n hn
  by_contra! h
  exact hn.not_ge (strictAntiOn_remainderCentre M (ht n).le (le_max_left 0 b)
    (h.trans_le (le_max_right 0 b))).le

theorem centre_ratio :
    Tendsto (fun n => r (t n) / δ n) atTop (𝓝 M.evidence) := by
  have hr : Tendsto (fun n => remainderCentre M (t n) / δ n) atTop (𝓝 M.evidence) := by
    have he (n : ℕ) : remainderCentre M (t n) / δ n = M.evidence / (1 + δ n) := by
      rw [centre_identity M (hδ n) (hc n)]
      field_simp [(hδ n).ne']
    simp_rw [he]
    simpa using! (tendsto_const_nhds (x := M.evidence)).div (hd.const_add 1) (by norm_num)
  have hm := (remainder_div_mass M).comp (centre_atTop M hδ hd ht hc)
  have h := hr.div hm one_ne_zero
  rw [div_one] at h
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp [(remainderCentre_pos M (ht n).le).ne', (show 0 < r (t n) from Real.exp_pos _).ne']

theorem centre_log :
    Tendsto (fun n => t n + Real.log (δ n)) atTop (𝓝 (-Real.log M.evidence)) := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  apply ((centre_ratio M hδ hd ht hc).log hZ.ne').neg.congr'
  refine Eventually.of_forall fun n => ?_
  change -Real.log (r (t n) / δ n) = t n + Real.log (δ n)
  rw [Real.log_div (show 0 < r (t n) from Real.exp_pos _).ne' (hδ n).ne', r, Real.log_exp]
  ring

end ParticleReview.Shrinking
