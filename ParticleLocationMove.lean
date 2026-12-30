module

public import ParticleLocationDisc
public import ParticleLocationDefs
import Mathlib.MeasureTheory.Group.Measure

/-! # Physical location proposals on a restricted square

The off-diagonal density is relative to the conditioned prior. The
normalization by its mass cancels in the moving probability. At every
seed, the moving part is exactly a translated uniform ellipse draw
restricted to the allowed portion of the square. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped Classical
namespace ParticleReview.Location
open Gate CurvedRidge

def restricted (A : Set (ℝ × ℝ)) : Measure (ℝ × ℝ) := prior[|A]

def weight (A : Set (ℝ × ℝ)) (p : Shape) (x y : ℝ × ℝ) : ℝ :=
  if y-x ∈ region p then prior.real A * det p / volume.real disc else 0

variable {A V : Set (ℝ × ℝ)}

theorem restricted_probability (ha : 0 < prior.real A) : IsProbabilityMeasure (restricted A) :=
  cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp ha).1.ne'

theorem restricted_real (hA : MeasurableSet A) (V : Set (ℝ × ℝ)) :
    (restricted A).real V = (prior.real A)⁻¹ *
      volume.real ((A ∩ V) ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)) := by
  rw [measureReal_def,restricted,cond_apply hA,ENNReal.toReal_mul,ENNReal.toReal_inv]
  congr 1
  rw [prior,unitDraw,Measure.prod_restrict,← Measure.volume_eq_prod,
    Measure.restrict_apply' (measurableSet_Ioo.prod measurableSet_Ioo)]
  rfl

theorem region_probability (p : Shape) : IsProbabilityMeasure (volume[|region p]) :=
  cond_isProbabilityMeasure_of_finite (ENNReal.toReal_pos_iff.mp (region_pos p)).1.ne'
    (region_finite p)

theorem disc_probability : IsProbabilityMeasure (volume[|disc]) :=
  cond_isProbabilityMeasure_of_finite (ENNReal.toReal_pos_iff.mp disc_pos).1.ne' disc_finite

private theorem translated (hA : MeasurableSet A) (p : Shape) (x : ℝ × ℝ)
    (hV : MeasurableSet V) :
    volume.real ((A ∩ (V ∩ {y | y-x ∈ region p})) ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)) =
      volume.real (region p ∩ {d | x+d ∈ V ∧ x+d ∈ A ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)}) := by
  have ht : MeasurePreserving (fun d : ℝ × ℝ => x+d) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume x.1).prod (measurePreserving_add_left volume x.2)
  have hr : MeasurableSet {y | y-x ∈ region p} :=
    (measurable_id.sub_const x) (measurableSet_region p)
  have hS := (hA.inter (hV.inter hr)).inter
    (measurableSet_Ioo.prod measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1))
  rw [measureReal_def,← ht.measure_preimage hS.nullMeasurableSet,measureReal_def]
  congr 2
  ext d
  simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,add_sub_cancel_left]
  tauto

/-- This equality holds even outside the support of the conditioned prior.
All mass omitted by the support restriction is available for holding. -/
theorem weight_integral (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (p : Shape) (x : ℝ × ℝ) (hV : MeasurableSet V) :
    (∫ y in V, weight A p x y ∂restricted A) =
      (volume[|region p]).real {d | x+d ∈ V ∧ x+d ∈ A ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)} := by
  have hr : MeasurableSet {y | y-x ∈ region p} :=
    (measurable_id.sub_const x) (measurableSet_region p)
  have hw : weight A p x = {y | y-x ∈ region p}.indicator
      (fun _ => prior.real A * det p / volume.real disc) := by
    funext y
    simp [weight,Set.indicator]
  rw [hw,setIntegral_indicator hr,setIntegral_const,smul_eq_mul,restricted_real hA,
    translated hA p x hV]
  conv_rhs =>
    rw [measureReal_def,cond_apply (measurableSet_region p),ENNReal.toReal_mul,
      ENNReal.toReal_inv,← measureReal_def,← measureReal_def,region_volume]
  field_simp [ha.ne',disc_pos.ne',(det_pos p).ne']

theorem weight_mass (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (p : Shape) (x : ℝ × ℝ) : (∫ y, weight A p x y ∂restricted A) ≤ 1 := by
  let := region_probability p
  rw [← setIntegral_univ,weight_integral hA ha p x MeasurableSet.univ]
  exact measureReal_le_one

end ParticleReview.Location
