module

public import ParticleSectionReplaceTests

/-! # Changing the actual terminal cut to a prescribed nearby radius

The historical mesh controls the entire cell, including ties. On the
root event its left endpoint belongs to the deterministic near family.
The small-test estimate applies to that family before any event or
endpoint is selected from the history.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool

private theorem population_top : Tendsto population atTop atTop := by
  unfold population
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem budget_close {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n =>
      (4 * sectionBudget n (NestedSampling.completed n H) (3 * log (population n)) +
        4 * exp H) / sqrt (population n)) atTop (𝓝 0) := by
  have hv : Tendsto (fun n => 4 * exp H / sqrt (population n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp population_top)
  simpa only [add_div,mul_div_assoc,mul_zero,add_zero] using
    ((sectionBudget_small hH 3).const_mul 4).add hv

private theorem confidence_close {n : ℕ} (hn : 60 ≤ population n) :
    60 * exp (-(3 * log (population n))) ≤ 1 / population n ^ 2 := by
  have hp : 0 < population n := by linarith
  rw [sectionBudget_tail, Real.rpow_neg hp.le,
    show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  exact hn

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H C : ℝ}

attribute [local irreducible] Slice.past recordSum fluid

/-- The probability bound for (3) on the original labelled law. Failure is
 at most the inverse population squared, for one deterministic
mark and time at a time, with a uniform population threshold. -/
theorem SectionRun.replace_cut (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) : ReplaceCut π μ D Q z F H C ε := by
  obtain ⟨A,hA,hroot⟩ := S.root hH
  have hw : 0 ≤ 2 + 12*A + C := by positivity
  filter_upwards [population_top.eventually (eventually_ge_atTop 60),
    (Real.tendsto_log_atTop.comp population_top).eventually (eventually_ge_atTop 1),
    (budget_close hH).eventually_lt_const (half_pos hε),
    S.close_cells hH hw (show 0 < ε / 4 by positivity)] with n hn hlog hbudget hcells
  intro j hj b _ hb f hf hf'
  have hp : 0 < population n := by linarith
  have hl : 1 ≤ log (population n) := hlog
  have ht : 0 ≤ 3 * log (population n) := by linarith
  let B := sectionBudget n (NestedSampling.completed n H) (3 * log (population n))
  have hB : 4 * B + 4 * exp H < ε / 2 * sqrt (population n) :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr hp)).mp hbudget
  have hr := hroot hf hf' n _ ht
  have hm := mesh_confidence μ S.joint S.rank S.uniform S.draw S.bound n
    (NestedSampling.completed n H) (3 * log (population n))
  obtain ⟨hT,hL⟩ := replace_families S.joint S.rank S.uniform hf hf'
  have hu := hcells b _ hT
  have hv := hcells b _ hL
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (le_trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add hr hm))
        ((measureReal_union_le _ _).trans (add_le_add hu hv)))
      (le_trans (by linarith only) (confidence_close hn))))
  filter_upwards [cuts_mem_unit π μ S.joint S.rank S.uniform S.draw S.bound n] with ζ hunit
  intro hbad
  by_contra h
  let t := Slice.past z F j ζ
  let o := (ζ.2 j).1
  let a := cut z t.2 o
  let R := fun g => recordSum z g t - fluid π z n j g
  have hcut : RootGood π z F f n H (A * (1 + 3 * log (population n)) * sqrt (population n)) ζ :=
    by by_contra he; exact h (.inl (.inl fun hh => he hh.1))
  have hmesh : MeshGood D Q z t B :=
    by by_contra he; exact h (.inl (.inr ⟨j,hj,he⟩))
  obtain ⟨i,hi⟩ := section_cell (hunit j o) n
  have hnear := close_cell_width hA.le hC hl hi ((hcut j hj).2 o) hb
  have hhalf {u : ℝ → X → ℝ} (hu' : ReplaceFamily π D Q z u)
      (hu'' : ε * sqrt (population n) ≤ |R (u a) - R (u b)|) :
      ε / 4 * sqrt (population n) ≤ |R (fun x => (u (leftEdge i) x - u b x) / 2)| := by
    have he : |R (u a) - R (u b)| ≤ 4 * B + 4 * exp H +
        2 * |R (fun x => (u (leftEdge i) x - u b x) / 2)| :=
      hu'.compare hmesh hi (event_time_le hH hj) b
    linarith only [hB,he,hu'']
  change ε * sqrt (population n) ≤ |R (maskedStep D Q z a f) - R (maskedStep D Q z b f)| ∨
      ε * sqrt (population n) ≤ |R (fun x => if z x < a then f x else 0) -
        R (fun x => if z x < b then f x else 0)| at hbad
  rcases hbad with hbad|hbad
  · exact h (.inr (.inl ⟨j,hj,i,hnear,hhalf (u := fun a => maskedStep D Q z a f) hT hbad⟩))
  · exact h (.inr (.inr ⟨j,hj,i,hnear,hhalf (u := fun a x => if z x < a then f x else 0) hL hbad⟩))

end ParticleReview.Growing
