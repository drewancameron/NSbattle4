module

public import ParticleLocationMove
public import ParticleLocationKernel

/-! # Direct simulation from the same uniform disc for every shape

Apply the inverse fitted matrix to a fresh disc draw. Add the resulting
displacement at the current seed. A proposal outside the allowed part
of the unit square consumes the attempt and retains the seed. This law
is pointwise and comes before the strict rank test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace ParticleReview.Location
open Gate CurvedRidge

def inside (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  A ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)

def propose (A : Set (ℝ × ℝ)) (p : Shape) (x u : ℝ × ℝ) : ℝ × ℝ :=
  if x + unmul p u ∈ inside A then x + unmul p u else x

variable {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)

include hA in
theorem measurableSet_inside : MeasurableSet (inside A) :=
  hA.inter (measurableSet_Ioo.prod measurableSet_Ioo)

include hA in
theorem measurable_joint_propose :
    Measurable (fun z : Shape × (ℝ × ℝ) × (ℝ × ℝ) => propose A z.1 z.2.1 z.2.2) := by
  have hy : Measurable (fun z : Shape × (ℝ × ℝ) × (ℝ × ℝ) => z.2.1 + unmul z.1 z.2.2) :=
    measurable_snd.fst.add (continuous_joint_unmul.measurable.comp
      (measurable_fst.prodMk measurable_snd.snd))
  exact Measurable.ite (hy (measurableSet_inside hA)) hy measurable_snd.fst

include hA in
theorem measurable_propose (p : Shape) (x : ℝ × ℝ) : Measurable (propose A p x) :=
  (measurable_joint_propose hA).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

include hA in
/-- The direct draw has the specified moving density and all omitted
probability at x, even at a seed outside the support of the prior. -/
theorem propose_law (ha : 0 < prior.real A)
    (F : Family (ℝ × ℝ) (restricted A)) (hw : F.w = weight A) (p : Shape) (x : ℝ × ℝ) :
    letI := restricted_probability ha
    (volume[|disc]).map (propose A p x) = F.kernel p x := by
  let := restricted_probability ha
  let := disc_probability
  let := region_probability p
  have hm := measurable_propose hA p x
  let μ := (volume[|disc]).map (propose A p x)
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    disc_probability
  have he (V : Set (ℝ × ℝ)) (hV : MeasurableSet V) (hx : x ∉ V) :
      μ V = F.kernel p x V := by
    let S := {d | x+d ∈ V ∧ x+d ∈ inside A}
    have hs : MeasurableSet S :=
      (measurable_const.add measurable_id) (hV.inter (measurableSet_inside hA))
    have hp : propose A p x ⁻¹' V = unmul p ⁻¹' S := by
      ext u
      by_cases h : x + unmul p u ∈ inside A <;> simp [propose,S,h,hx]
    unfold μ
    rw [Measure.map_apply hm hV,hp,(unmul_law p).measure_preimage hs.nullMeasurableSet,
      F.kernel_apply_set p x hV,indicator_of_notMem hx,add_zero,
      ← ofReal_integral_eq_lintegral_ofReal (F.integrable p x).integrableOn
        (ae_of_all _ (F.nonneg p x)),hw,weight_integral hA ha p x hV,ofReal_measureReal]
    rfl
  change μ = F.kernel p x
  ext V hV
  by_cases hx : x ∈ V
  · rw [← compl_compl V,prob_compl_eq_one_sub hV.compl,
      prob_compl_eq_one_sub hV.compl,he _ hV.compl (notMem_compl_iff.mpr hx)]
  exact he V hV hx

end ParticleReview.Location
