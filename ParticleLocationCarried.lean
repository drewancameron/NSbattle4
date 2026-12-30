module

public import ParticleLocationInference
public import ParticleLocationPhysical
public import ParticleLocationVariation

/-! # Direct location draws with a carried tie coordinate

A displacement inside the truncated square takes a fresh uniform
coordinate. A failed support test holds the entire old pair. The law
holds for every seed before the subsequent strict rank test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped Classical
namespace ParticleReview.Location
open Gate CurvedRidge

/-- Away from the old pair, the carried kernel integrates each section
of the destination set against the same physical jump density. -/
theorem Family.carried_apply_of_notMem {E : Type*} [MeasurableSpace E] {π : Measure E}
    [IsProbabilityMeasure π] (F : Family E π) (p : Shape) (x : E × ℝ) {V : Set (E × ℝ)}
    (hV : MeasurableSet V) (hx : x ∉ V) :
    F.carried.kernel p x V = ∫⁻ v, ∫⁻ y in (fun a => (a,v)) ⁻¹' V,
      ENNReal.ofReal (F.w p x.1 y) ∂π ∂unitDraw := by
  let g := fun y => ENNReal.ofReal (F.carried.w p x y)
  have hg : Measurable g := (F.carried.section_measurable p x).ennreal_ofReal
  rw [F.carried.kernel_apply_set p x hV,indicator_of_notMem hx,add_zero,
    ← lintegral_indicator hV,lintegral_prod_symm' _ (hg.indicator hV)]
  apply lintegral_congr
  intro v
  have hs : MeasurableSet ((fun a => (a,v)) ⁻¹' V) := measurable_prodMk_right hV
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases h : (y,v) ∈ V
  · rw [indicator_of_mem h,indicator_of_mem (show y ∈ (fun a => (a,v)) ⁻¹' V from h)]
    rfl
  rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ (fun a => (a,v)) ⁻¹' V from h)]

def proposePair (A : Set (ℝ × ℝ)) (p : Shape) (x u : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if x.1 + unmul p u.1 ∈ inside A then (x.1 + unmul p u.1,u.2) else x

variable {A : Set (ℝ × ℝ)} (hA : MeasurableSet A)

include hA in
theorem measurable_joint_proposePair :
    Measurable (fun z : Shape × ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) =>
      proposePair A z.1 z.2.1 z.2.2) := by
  have hy : Measurable (fun z : Shape × ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) =>
      z.2.1.1 + unmul z.1 z.2.2.1) :=
    measurable_snd.fst.fst.add (continuous_joint_unmul.measurable.comp
      (measurable_fst.prodMk measurable_snd.snd.fst))
  exact Measurable.ite (hy (measurableSet_inside hA))
    (hy.prodMk measurable_snd.snd.snd) measurable_snd.fst

include hA in
theorem measurable_proposePair (p : Shape) (x : (ℝ × ℝ) × ℝ) :
    Measurable (proposePair A p x) :=
  (measurable_joint_proposePair hA).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem proposePair_law (ha : 0 < prior.real A) (p : Shape) (x : (ℝ × ℝ) × ℝ) :
    letI := restricted_probability ha
    ((volume[|disc]).prod unitDraw).map (proposePair A p x) =
      (ellipse hA ha).carried.kernel p x := by
  let := restricted_probability ha
  let := disc_probability
  let := region_probability p
  let F := ellipse hA ha
  have hm := measurable_proposePair hA p x
  let μ := ((volume[|disc]).prod unitDraw).map (proposePair A p x)
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (by infer_instance)
  have he (V : Set ((ℝ × ℝ) × ℝ)) (hV : MeasurableSet V) (hx : x ∉ V) :
      μ V = F.carried.kernel p x V := by
    unfold μ
    rw [Measure.map_apply hm hV,Measure.prod_apply_symm (hm hV),
      F.carried_apply_of_notMem p x hV hx]
    apply lintegral_congr
    intro v
    let W := (fun y => (y,v)) ⁻¹' V
    have hW : MeasurableSet W := measurable_prodMk_right hV
    let S := {d | x.1+d ∈ W ∧ x.1+d ∈ inside A}
    have hs : MeasurableSet S :=
      (measurable_const.add measurable_id) (hW.inter (measurableSet_inside hA))
    have hp : (fun u => (u,v)) ⁻¹' (proposePair A p x ⁻¹' V) = unmul p ⁻¹' S := by
      ext u
      by_cases h : x.1 + unmul p u ∈ inside A <;> simp [proposePair,S,W,h,hx]
    rw [hp,(unmul_law p).measure_preimage hs.nullMeasurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (F.integrable p x.1).integrableOn
        (ae_of_all _ (F.nonneg p x.1)),show F.w = weight A from rfl,
      weight_integral hA ha p x.1 hW,ofReal_measureReal]
    rfl
  change μ = F.carried.kernel p x
  ext V hV
  by_cases hx : x ∈ V
  · rw [← compl_compl V,prob_compl_eq_one_sub hV.compl,
      prob_compl_eq_one_sub hV.compl,he _ hV.compl (notMem_compl_iff.mpr hx)]
  exact he V hV hx

end ParticleReview.Location
