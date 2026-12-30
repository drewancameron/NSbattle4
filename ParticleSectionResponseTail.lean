module

public import ParticleSectionResponseBound
public import ParticleSectionResponseRate
public import ParticleSectionReplace

/-! # The local response error is negligible at each deterministic time

There is one population threshold for all times in the fixed horizon.
The exceptional event may vary with the deterministic time. Taking
excess 2 log N for both the mesh and the root estimate gives an
inverse-square bound, enough to integrate the squared error. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K s : ℝ} {n j : ℕ}

private theorem response_confidence (n : ℕ) :
    14 * exp (-(2 * Real.log (population n))) + 2 * exp (-(2 * Real.log (population n))) +
      (1 / population n ^ 2 + 1 / population n ^ 2) ≤ 18 / population n ^ 2 := by
  have hn : 0 < population n := by unfold population; positivity
  rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hn]
  field_simp
  norm_num

attribute [local irreducible] Slice.past recordSum fluid

set_option maxHeartbeats 800000 in
theorem SectionRun.response_tail_sq (S : SectionRun π μ ν D Q z F)
    (E : SectionEquation D Q z f B H K) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 H, (directLaw π μ n).real
      {ζ | δ * sqrt (population n) ≤ |responseError π μ z F f B H s ζ|} ≤
        18 / population n ^ 2 := by
  obtain ⟨C,_,hc⟩ := S.root E.horizon
  have hH := E.horizon
  have hcut := S.replace_cut hH (show 0 ≤ H+1 by positivity) (δ/6) (by positivity)
  unfold ReplaceCut at hcut
  filter_upwards [hcut,(response_budget_small_mul hH C K 2).eventually_lt_const (half_pos hδ)]
    with n hreplace hsmall
  intro s hs
  have hn : 0 < population n := by unfold population; positivity
  have hlog : 0 ≤ Real.log (population n) :=
    Real.log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  let i := NestedSampling.completed n s
  let r := exp (-s)
  let P := sectionPrimitive B H s
  let M := C * (1 + 2 * Real.log (population n)) * sqrt (population n)
  let b := sectionBudget n (NestedSampling.completed n H) (2 * Real.log (population n))
  obtain ⟨hi,_,hgap,_,_⟩ := response_clock n hs
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩
  have hbase := hreplace i hi r hr hgap
  have h1 := hbase f E.mark E.unit
  have h2 := hbase P (E.measurable_primitive s) (E.primitive s hs)
  have h3 := hc E.mark E.unit n _ (mul_nonneg zero_le_two hlog)
  have h4 := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n
    (NestedSampling.completed n H) (2 * Real.log (population n))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add h3 h4))
      ((measureReal_union_le _ _).trans (add_le_add h1 h2))).trans (response_confidence n)))
  filter_upwards [S.ordered n,cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n]
    with ζ ho ha
  intro hbad
  by_contra he
  have hroot : RootGood π z F f n H M ζ :=
    by by_contra h; exact he (.inl (.inl fun h' => h h'.1))
  have hm : MeshGood D Q z (Slice.past z F i ζ) b :=
    by by_contra h; exact he (.inl (.inr ⟨i,hi,h⟩))
  have hh := S.response_bound E hs (ζ := ζ) (e := δ/6 * sqrt (population n))
    (ho i) hm (ha i _) hroot
    (lt_of_not_ge (fun h => he (.inr (.inl (.inl h))))).le
    (lt_of_not_ge (fun h => he (.inr (.inl (.inr h))))).le
    (lt_of_not_ge (fun h => he (.inr (.inr (.inl h))))).le
  have hs' := (div_lt_iff₀ (Real.sqrt_pos.mpr hn)).mp hsmall
  apply not_lt_of_ge hbad
  refine hh.trans_lt ?_
  unfold b M
  linarith only [hs']

theorem SectionRun.response_tail (S : SectionRun π μ ν D Q z F)
    (E : SectionEquation D Q z f B H K) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 H, (directLaw π μ n).real
      {ζ | δ * sqrt (population n) ≤ |responseError π μ z F f B H s ζ|} ≤
        18 / population n := by
  filter_upwards [S.response_tail_sq E δ hδ] with n h
  intro s hs
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (h s hs).trans (div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le hn)
    (by rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hn) hn))

end ParticleReview.Growing
