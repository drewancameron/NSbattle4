module

public import ParticleSectionCancel

/-! # Discounted drift replacement at arbitrary bounded-in-probability indices

Fix the confidence parameter for the cut before taking the population
limit. The mesh budget at log N is negligible on the root scale. The
comparison holds on every prefix of the horizon on a common event.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

variable {H : ℝ}

private theorem pop_limit : Tendsto population atTop atTop := by
  unfold population
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem residual_small (hH : 0 ≤ H) (C : ℝ) :
    Tendsto (fun n =>
      (1 + 2 * sectionBudget n (NestedSampling.completed n H) (1 * Real.log (population n)) +
        2 * Real.exp (2 * H) * (3 * (C * Real.sqrt (population n)) + 1)^2 / population n) /
          Real.sqrt (population n)) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp pop_limit
  have hi : Tendsto (fun n => 1 / Real.sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have he := ((((hi.const_add (3 * C)).pow 2).const_mul
    (2 * Real.exp (2 * H))).div_atTop hs)
  have hl := (hi.add ((sectionBudget_small hH 1).const_mul 2)).add he
  simp only [mul_zero,add_zero] at hl
  refine hl.congr fun n => ?_
  have hn : 0 < population n := by unfold population; positivity
  have hr := Real.sqrt_pos.mpr hn
  have hid : (3 * C + 1 / Real.sqrt (population n))^2 =
      (3 * (C * Real.sqrt (population n)) + 1)^2 / population n := by
    rw [← Real.sq_sqrt hn.le, Real.sqrt_sq hr.le, ← div_pow]
    congr 1
    field_simp
  simp only [Function.comp_apply,hid,add_div,mul_div_assoc]

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem discount_residual_uniform (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H,
      ε ≤ |discountDrift μ z F f j ζ - discountDeviation π D Q z F f j ζ|}) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := S.root hH
  have he : Tendsto (fun v : ℝ => 14 * Real.exp (-v)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (14:ℝ)
  have hm : Tendsto (fun n => 2 * population n ^ (-(1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_neg_one, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp pop_limit).const_mul (2:ℝ)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (he.eventually_lt_const (half_pos hδ))).exists
  filter_upwards [(residual_small hH (C * (1+v))).eventually_lt_const hε,
    hm.eventually_lt_const (half_pos hδ)] with n hn hm'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have hg := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n
    (NestedSampling.completed n H) (1 * Real.log (population n))
  rw [sectionBudget_tail] at hg
  refine lt_of_le_of_lt (le_trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add hg (hc hf hb n v hv)))) ?_
  · filter_upwards [S.ordered n,cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n]
      with ζ ho ha
    rintro ⟨j,hj,hbad⟩
    by_contra he'
    have hmesh : ∀ i ≤ NestedSampling.completed n H, MeshGood D Q z (Slice.past z F i ζ)
        (sectionBudget n (NestedSampling.completed n H) (1 * Real.log (population n))) :=
      fun i hi => by by_contra h; exact he' (.inl ⟨i,hi,h⟩)
    have hr : RootGood π z F f n H (C * (1+v) * Real.sqrt (population n)) ζ :=
      by by_contra h; exact he' (.inr (fun ht => h ht.1))
    exact hn.not_ge (hbad.trans (S.cancel_discount hf hb hH ho ha hmesh hr hj))
  · exact (add_lt_add hm' hv').trans_eq (add_halves δ)

/-- The index may depend on the entire direct noise stream. -/
theorem discount_residual (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hH : 0 ≤ H) (J : ∀ n, DirectNoise X Ω n → ℕ)
    (hJ : Tendsto (fun n => (directLaw π μ n).real
      {ζ | NestedSampling.completed n H < J n ζ}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |discountDrift μ z F f (J n ζ) ζ - discountDeviation π D Q z F f (J n ζ) ζ|})
      atTop (𝓝 0) := by
  have he := hJ.add (S.discount_residual_uniform hf hb hH ε hε)
  rw [zero_add] at he
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => (measureReal_mono ?_).trans (measureReal_union_le _ _)) he
  intro ζ hζ
  rcases lt_or_ge (NestedSampling.completed n H) (J n ζ) with h|h
  · exact .inl h
  exact .inr ⟨J n ζ,h,hζ⟩

theorem discount_residual_consistent (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (J : ∀ n, DirectNoise X Ω n → ℕ)
    (hJ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (directLaw π μ n).real
      {ζ | δ ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |discountDrift μ z F f (J n ζ) ζ - discountDeviation π D Q z F f (J n ζ) ζ|})
      atTop (𝓝 0) := by
  refine S.discount_residual hf hb (show 0 ≤ t+1 by positivity) J ?_ ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) (hJ 1 one_pos)
  intro ζ hζ
  change 1 ≤ |(J n ζ : ℝ) / population n - t|
  by_contra h
  have hn : 0 < population n := by unfold population; positivity
  have ha : (J n ζ : ℝ) / population n ≤ t+1 := by
    have hh := (le_abs_self _).trans (not_le.mp h).le
    linarith
  exact not_le_of_gt hζ (Nat.le_floor ((div_le_iff₀' hn).mp ha))

end SectionRun
end ParticleReview.Growing
