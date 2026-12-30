module

public import ParticleLocationMatrix
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Normalized uniform displacement in a fitted ellipse

The fitted matrix maps the physical ellipse to a fixed disc of radius
one half. Its determinant controls the change of volume. Applying the
explicit inverse to a uniform draw in the disc gives a uniform draw
in the ellipse, with a single jointly measurable map for every shape. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Location
open Gate

def disc : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1/4}

def region (p : Shape) : Set (ℝ × ℝ) := {x | level p x < 1/4}

theorem region_eq (p : Shape) : region p = mul p ⁻¹' disc := rfl

theorem open_disc : IsOpen disc :=
  isOpen_lt (show Continuous (fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2) by fun_prop) continuous_const

theorem measurableSet_disc : MeasurableSet disc := open_disc.measurableSet

theorem measurableSet_region (p : Shape) : MeasurableSet (region p) :=
  (continuous_mul p).measurable measurableSet_disc

theorem disc_finite : volume disc ≠ ⊤ := by
  refine measure_ne_top_of_subset ?_ Hard.box_finite
  intro x hx
  change x.1 ^ 2 + x.2 ^ 2 < 1/4 at hx
  change (-1 ≤ x.1 ∧ -1 ≤ x.2) ∧ (x.1 ≤ 1 ∧ x.2 ≤ 1)
  constructor <;> constructor <;> linarith only [hx,sq_nonneg x.1,sq_nonneg x.2,
    sq_nonneg (x.1 - 1),sq_nonneg (x.1 + 1),sq_nonneg (x.2 - 1),sq_nonneg (x.2 + 1)]

theorem disc_pos : 0 < volume.real disc := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hz : (0:ℝ × ℝ) ∈ disc := by norm_num [disc]
  exact ENNReal.toReal_pos (open_disc.measure_pos volume ⟨_,hz⟩).ne' disc_finite

private def linear (p : Shape) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![a p,c p;c p,b p]

private theorem coe_linear (p : Shape) : ⇑(linear p) = mul p := by
  funext x
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ _

private theorem det_linear (p : Shape) : LinearMap.det (linear p) = det p := by
  simp only [linear,LinearMap.det_toLin,Matrix.det_fin_two_of,det,sq]

theorem volume_preimage_mul (p : Shape) (S : Set (ℝ × ℝ)) :
    volume (mul p ⁻¹' S) = ENNReal.ofReal (det p)⁻¹ * volume S := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : LinearMap.det (linear p) ≠ 0 := by rw [det_linear]; exact (det_pos p).ne'
  rw [← coe_linear,Measure.addHaar_preimage_linearMap volume hd,det_linear,
    abs_of_pos (inv_pos.mpr (det_pos p))]

theorem volume_image_mul (p : Shape) (S : Set (ℝ × ℝ)) :
    volume (mul p '' S) = ENNReal.ofReal (det p) * volume S := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [← coe_linear,Measure.addHaar_image_linearMap volume,det_linear,abs_of_pos (det_pos p)]

theorem region_finite (p : Shape) : volume (region p) ≠ ⊤ := by
  rw [region_eq,volume_preimage_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top disc_finite

theorem region_volume (p : Shape) : volume.real (region p) = volume.real disc / det p := by
  rw [measureReal_def,region_eq,volume_preimage_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr (det_pos p)).le,div_eq_inv_mul]
  rfl

theorem region_pos (p : Shape) : 0 < volume.real (region p) := by
  rw [region_volume]
  exact div_pos disc_pos (det_pos p)

/-- Transform a fixed disc draw into a physical displacement. -/
def unmul (p : Shape) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((b p * z.1 - c p * z.2) / det p, (a p * z.2 - c p * z.1) / det p)

theorem continuous_joint_unmul : Continuous (fun z : Shape × ℝ × ℝ => unmul z.1 z.2) := by
  have hd : Continuous (fun z : Shape × ℝ × ℝ => det z.1) := continuous_det.comp continuous_fst
  have hn (z : Shape × ℝ × ℝ) : det z.1 ≠ 0 := (det_pos _).ne'
  unfold unmul a b c
  exact (Continuous.div (by fun_prop) hd hn).prodMk (Continuous.div (by fun_prop) hd hn)

theorem continuous_unmul (p : Shape) : Continuous (unmul p) :=
  continuous_joint_unmul.comp (continuous_const.prodMk continuous_id)

theorem mul_unmul (p : Shape) (x : ℝ × ℝ) : mul p (unmul p x) = x := by
  have hd := (det_pos p).ne'
  ext <;> simp only [mul,unmul] <;> field_simp <;> unfold det <;> ring

theorem unmul_mul (p : Shape) (x : ℝ × ℝ) : unmul p (mul p x) = x := by
  have hd := (det_pos p).ne'
  ext <;> simp only [mul,unmul] <;> field_simp <;> unfold det <;> ring

theorem image_region (p : Shape) : mul p '' region p = disc := by
  rw [region_eq,image_preimage_eq _ (Function.LeftInverse.surjective (mul_unmul p))]

theorem unmul_law (p : Shape) :
    MeasurePreserving (unmul p) (volume[|disc]) (volume[|region p]) := by
  refine ⟨(continuous_unmul p).measurable,?_⟩
  ext S hS
  have he : disc ∩ unmul p ⁻¹' S = mul p '' (region p ∩ S) := by
    ext z
    constructor
    · intro hz
      refine ⟨unmul p z,⟨?_,hz.2⟩,mul_unmul p z⟩
      change mul p (unmul p z) ∈ disc
      rw [mul_unmul]
      exact hz.1
    · rintro ⟨x,⟨hx,hs⟩,rfl⟩
      exact ⟨hx,show unmul p (mul p x) ∈ S by rwa [unmul_mul]⟩
  rw [Measure.map_apply (continuous_unmul p).measurable hS,cond_apply measurableSet_disc,
    cond_apply (measurableSet_region p),he,← image_region p,volume_image_mul,volume_image_mul]
  have hn := (ENNReal.ofReal_pos.mpr (det_pos p)).ne'
  rw [ENNReal.mul_inv (Or.inl hn) (Or.inl ENNReal.ofReal_ne_top),← mul_assoc,
    mul_right_comm (ENNReal.ofReal (det p))⁻¹,
    ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top,one_mul]

end ParticleReview.Location
