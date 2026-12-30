module

public import ParticleSliceBand

/-! # The three-stage walk forgets its starting state on the closed cut -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
variable {X : Type} [MeasurableSpace X] {z f : X → ℝ} {a c B : ℝ}
    (π : Measure X) [IsProbabilityMeasure π] (hz : Measurable z)
    (h : π.map z = unitDraw) (hc : 0 < c) (hu : c ≤ 1/2)

theorem last_lower (a : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (x : X) (hx : z x < c) :
    (last π hz h hc hu).op z a f x =
      (coin π[|U z c] z a).val * ((∫ y, if z y < a then f y else 0 ∂π[|U z c]) + f x) := by
  let := cond_U π hz h hc hu
  rw [Stage.op_eq _ hz a hf hb]
  dsimp only [last]
  rw [swap_apply,ite_eq_left hx]
  simp_rw [apply_ite f]
  rw [censored_mean _ hz a hf hb]
  linear_combination -f x * coin_eq π[|U z c] z a

theorem last_upper (ha : c ≤ a) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (x : X) (hx : x ∈ U z c) :
    (last π hz h hc hu).op z a f x =
      (coin π[|U z c] z a).val * (∫ y, f y ∂π[|C z c]) +
      (1 - (coin π[|U z c] z a).val) * f x := by
  rw [Stage.op_eq _ hz a hf hb]
  dsimp only [last]
  rw [swap_apply,ite_eq_right (not_lt.mpr hx.1),ite_eq_left hx.2, below π hz ha]

theorem after_lower (ha : c ≤ a) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (x : X) (hx : z x < c) :
    (middle π hz h hc hu).op z a ((last π hz h hc hu).op z a f) x =
      (coin π[|U z c] z a).val *
      ((∫ y, if z y < a then f y else 0 ∂π[|U z c]) + ∫ y, f y ∂π[|C z c]) := by
  let := cond_C π hz h hc hu
  have hi : Integrable f π[|C z c] :=
    .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  let s := last π hz h hc hu
  rw [middle_eq _ _ _ _ _ a (s.measurable_op hz a hf) (s.abs_op_le z a hb),
    inner_apply,ite_eq_left hx,below π hz ha]
  have hi' (v : ℝ) : v + (∫ y, f y ∂π[|C z c]) = ∫ y, v + f y ∂π[|C z c] := by
    rw [integral_add (integrable_const _) hi]
    simp
  rw [hi',← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_cond_mem (μ := π) (measurable_C hz c)] with y hy
  exact last_lower π hz h hc hu a hf hb y hy

theorem after_upper (ha : c ≤ a) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (x : X) (hx : x ∈ U z c) :
    (middle π hz h hc hu).op z a ((last π hz h hc hu).op z a f) x =
      (coin π[|U z c] z a).val * (∫ y, f y ∂π[|C z c]) +
      (1 - (coin π[|U z c] z a).val) * f x := by
  let s := last π hz h hc hu
  rw [middle_eq _ _ _ _ _ a (s.measurable_op hz a hf) (s.abs_op_le z a hb),
    inner_apply,ite_eq_right (not_lt.mpr hx.1),integral_dirac' _ _ (by
      apply Measurable.stronglyMeasurable
      exact (s.measurable_op hz a hf).comp (Measurable.ite
        (measurableSet_lt hz measurable_const) measurable_id measurable_const))]
  rw [ite_self, last_upper π hz h hc hu ha hf hb x hx]

end ParticleReview.Slice
