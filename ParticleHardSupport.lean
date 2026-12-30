module

public import ParticleGateBalance

/-! # Positivity of a gated proposal depends only on the gate's support

Off the seed, a measurable set of destinations has positive attempted
probability exactly when the proposal charges the part of the set where
the gate is positive. On a set containing the seed the rejected mass
also enters. It suffices to have agreement also on the sets
where the gate is strictly below one. Both statements hold at a fixed
seed for an arbitrary Markov proposal, including atomic ones. No
reversibility, reference measure or topology is used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
variable {E : Type*} [MeasurableSpace E]

/-- Two nonnegative parts with almost surely equal positivity sets have
integrals that are positive together. -/
private theorem lintegral_pos_congr {μ : Measure E} {f g : E → ℝ} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ᵐ y ∂μ, 0 < f y ↔ 0 < g y) :
    0 < ∫⁻ y, ENNReal.ofReal (f y) ∂μ ↔ 0 < ∫⁻ y, ENNReal.ofReal (g y) ∂μ := by
  rw [pos_iff_ne_zero,pos_iff_ne_zero,ne_eq,ne_eq,lintegral_eq_zero_iff hf.ennreal_ofReal,
    lintegral_eq_zero_iff hg.ennreal_ofReal]
  refine not_congr ⟨fun hz => ?_,fun hz => ?_⟩
  · filter_upwards [hz,h] with y hy hpq
    rw [Pi.zero_apply,ENNReal.ofReal_eq_zero] at hy ⊢
    exact not_lt.mp fun hq => (hpq.mpr hq).not_ge hy
  · filter_upwards [hz,h] with y hy hpq
    rw [Pi.zero_apply,ENNReal.ofReal_eq_zero] at hy ⊢
    exact not_lt.mp fun hq => (hpq.mp hq).not_ge hy

variable (K : Kernel E E) [IsMarkovKernel K] (p q : E → E → Mix.Weight)
  (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))

omit [IsMarkovKernel K] in
include hp hq in
/-- Accepted mass in a measurable set of destinations. -/
private theorem accept_pos_iff (x : E) (V : Set E)
    (h : ∀ᵐ y ∂K x, 0 < (p x y : ℝ) ↔ 0 < (q x y : ℝ)) :
    0 < ∫⁻ y in V, ENNReal.ofReal (p x y : ℝ) ∂K x ↔
      0 < ∫⁻ y in V, ENNReal.ofReal (q x y : ℝ) ∂K x :=
  lintegral_pos_congr (measurable_subtype_coe.comp hp.of_uncurry_left)
    (measurable_subtype_coe.comp hq.of_uncurry_left) (ae_restrict_of_ae h)

omit [IsMarkovKernel K] in
include hp hq in
/-- Rejected mass returned to the seed. -/
private theorem reject_pos_iff (x : E)
    (hr : ∀ᵐ y ∂K x, (p x y : ℝ) < 1 ↔ (q x y : ℝ) < 1) :
    0 < ∫⁻ y, ENNReal.ofReal (1 - (p x y : ℝ)) ∂K x ↔
      0 < ∫⁻ y, ENNReal.ofReal (1 - (q x y : ℝ)) ∂K x :=
  lintegral_pos_congr (measurable_const.sub (measurable_subtype_coe.comp hp.of_uncurry_left))
    (measurable_const.sub (measurable_subtype_coe.comp hq.of_uncurry_left))
    (hr.mono fun _ hy => by rw [sub_pos,sub_pos]; exact hy)

/-- Away from the seed, two gates with the same positivity set under the
proposal from that seed charge the same measurable sets. The exceptional
set is null for the proposal at this seed only. -/
theorem kernel_pos_iff (x : E) {V : Set E} (hV : MeasurableSet V) (hx : x ∉ V)
    (h : ∀ᵐ y ∂K x, 0 < (p x y : ℝ) ↔ 0 < (q x y : ℝ)) :
    0 < Gate.kernel K p hp x V ↔ 0 < Gate.kernel K q hq x V := by
  rw [Gate.kernel_apply_set K p hp x hV,Gate.kernel_apply_set K q hq x hV,
    indicator_of_notMem hx,indicator_of_notMem hx,add_zero,add_zero]
  exact accept_pos_iff K p q hp hq x V h

/-- For a set that may contain the seed, also compare the sets on which
a proposal can be rejected. -/
theorem kernel_pos_all_iff (x : E) {V : Set E} (hV : MeasurableSet V)
    (h : ∀ᵐ y ∂K x, 0 < (p x y : ℝ) ↔ 0 < (q x y : ℝ))
    (hr : ∀ᵐ y ∂K x, (p x y : ℝ) < 1 ↔ (q x y : ℝ) < 1) :
    0 < Gate.kernel K p hp x V ↔ 0 < Gate.kernel K q hq x V := by
  by_cases hx : x ∈ V
  · rw [Gate.kernel_apply_set K p hp x hV,Gate.kernel_apply_set K q hq x hV,
      indicator_of_mem hx,indicator_of_mem hx,add_pos_iff,add_pos_iff]
    exact or_congr (accept_pos_iff K p q hp hq x V h) (reject_pos_iff K p q hp hq x hr)
  · exact kernel_pos_iff K p q hp hq x hV hx h

end ParticleReview.Hard
