module

public import ParticleSliceReset
public import ParticleSliceCover
public import ParticleSliceValue

/-! # Exact strict redraw from finitely many rank bands -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] {z f : X → ℝ} {a c B : ℝ}
    (π : Measure X) [IsProbabilityMeasure π] (hz : Measurable z)
    (h : π.map z = unitDraw) (hc : 0 < c) (hu : c ≤ 1/2)

/- The difference from the reset mean on passing upper states integrates
to zero. This also works when the passing upper fraction is zero. -/
include hz in
private theorem average_upper (a A : ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    let I := ∫ y, if z y < a then f y else 0 ∂π
    let p := (coin π z a).val
    (∫ y, if z y < a then p * A + (1-p)*f y else p*(I+A) ∂π) = p*(I+A) := by
  intro I p
  have hs : MeasurableSet {y | z y < a} := measurableSet_lt hz measurable_const
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hj : Integrable (fun y => if z y < a then f y else 0) π := hi.indicator hs
  have hk : Integrable (fun y => if z y < a then (1:ℝ) else 0) π :=
    (integrable_const _).indicator hs
  have e (y) : (if z y < a then p*A+(1-p)*f y else p*(I+A)) =
      p*(I+A) + (1-p)*(if z y < a then f y else 0) - (p*I)*(if z y < a then (1:ℝ) else 0) := by
    split <;> ring
  simp_rw [e]
  have hm : Integrable (fun y => p*(I+A) + (1-p)*(if z y < a then f y else 0)) π :=
    (integrable_const _).add (hj.const_mul _)
  rw [integral_sub hm (hk.const_mul _),integral_add (integrable_const _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  change p*(I+A)+(1-p)*I-p*I*Pool.mass π z a = p*(I+A)
  have hp : p * Pool.mass π z a = 1-p := coin_eq π z a
  linear_combination -I * hp

theorem band_resets (ha : c ≤ a) (hb' : a ≤ 2*c) :
    Resets z a (band π hz h hc hu) := by
  intro f B hf hb
  let := cond_C π hz h hc hu
  let := cond_U π hz h hc hu
  let I := ∫ y, if z y < a then f y else 0 ∂π[|U z c]
  let A := ∫ y, f y ∂π[|C z c]
  let p := (coin π[|U z c] z a).val
  let l := [middle π hz h hc hu,last π hz h hc hu]
  let g := applyList z a l f
  have hg := properties hz a l hf hb
  have gl (x : X) (hx : z x < c) : g x = p*(I+A) :=
    after_lower π hz h hc hu ha hf hb x hx
  refine ⟨p*(I+A),fun x hx => ?_⟩
  change (first π hz h hc hu).op z a g x = _
  rw [first_eq _ _ _ _ _ a hg.1 hg.2,swap_apply]
  by_cases hl : z x < c
  · rw [ite_eq_left hl]
    refine Eq.trans ?_ (average_upper π[|U z c] hz a A hf hb)
    apply integral_congr_ae
    filter_upwards [ae_cond_mem (μ := π) (measurable_U hz c)] with y hy
    by_cases hy' : z y < a
    · rw [ite_eq_left hy',ite_eq_left hy']
      exact after_upper π hz h hc hu ha hf hb y hy
    · rw [ite_eq_right hy',ite_eq_right hy']
      exact gl x hl
  · rw [ite_eq_right hl,ite_eq_left (hx.trans hb'),below π hz ha]
    refine Eq.trans (integral_congr_ae (g := fun _ => p*(I+A)) ?_) (by simp)
    filter_upwards [ae_cond_mem (μ := π) (measurable_C hz c)] with y hy
    exact gl y hy

include hz h in
theorem dyadic (k : ℕ) :
    ∃ l : List (Stage π), l.length = 3*(k+1) ∧
      ∀ a, (1/2:ℝ)^(k+1) ≤ a → a ≤ 1 → Resets z a l :=
  cover_dyadic π hz h (fun {c} hc hu {a} => band_resets π hz h (c := c) hc hu (a := a)) k

include hz h in
theorem finite_cover {b : ℝ} (hb : 0 < b) :
    ∃ l : List (Stage π), 0 < l.length ∧ ∀ a, b ≤ a → a ≤ 1 → Resets z a l :=
  cover π hz h (fun {c} hc hu {a} => band_resets π hz h (c := c) hc hu (a := a)) hb

end ParticleReview.Slice
