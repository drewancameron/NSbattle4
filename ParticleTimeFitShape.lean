module

public import ParticleMeshTimeLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! # A parameterized convolution shape for uncorrected time fits

For a family `R u` of probability laws on the line indexed by `u > 0`, the
law `timeFitLaw R p z` is the image of `R (exp z.1) ⊗ N(0,1)` under the
affine shape `w ↦ exp z.2.1 * (w.1 - (exp z.1)^p / (p+1)) + z.2.2 * w.2`.
It depends continuously on `z` when `R` is continuous, and it has no atoms
when every `R u` has none. The Gaussian coefficient `z.2.2` may vanish. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Shrinking
variable {R : (Set.Ioi (0:ℝ)) → ProbabilityMeasure ℝ}

def timeFitShape (p : ℝ) (z : ℝ × ℝ × ℝ) (w : ℝ × ℝ) : ℝ :=
  Real.exp z.2.1 * (w.1 - (Real.exp z.1)^p / (p+1)) + z.2.2 * w.2

theorem timeFitShape_continuous (p : ℝ) :
    Continuous (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => timeFitShape p q.1 q.2) := by
  have h : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => timeFitShape p q.1 q.2) =
      fun q => Real.exp q.1.2.1 * (q.2.1 - Real.exp (q.1.1 * p) / (p+1)) + q.1.2.2 * q.2.2 := by
    funext q
    simp only [timeFitShape, Real.exp_mul]
  rw [h]
  fun_prop

theorem timeFitShape_continuous_right (p : ℝ) (z : ℝ × ℝ × ℝ) :
    Continuous (timeFitShape p z) :=
  (timeFitShape_continuous p).comp
    (continuous_const.prodMk continuous_id : Continuous fun w : ℝ × ℝ => (z, w))

def timeFitLaw (R : (Set.Ioi (0:ℝ)) → ProbabilityMeasure ℝ) (p : ℝ) (z : ℝ × ℝ × ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨((R ⟨Real.exp z.1, Real.exp_pos _⟩ : Measure ℝ).prod (gaussianReal 0 1)).map
    (timeFitShape p z), (Measure.isProbabilityMeasure_map_iff
      (timeFitShape_continuous_right p z).measurable.aemeasurable).mpr inferInstance⟩

theorem timeFitLaw_continuous (p : ℝ) (h : Continuous R) : Continuous (timeFitLaw R p) := by
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hR : Continuous fun z : ℝ × ℝ × ℝ =>
      R ⟨Real.exp z.1, Real.exp_pos _⟩ :=
    h.comp (Continuous.subtype_mk (by fun_prop) _)
  have h1 : Continuous fun z : ℝ × ℝ × ℝ =>
      (R ⟨Real.exp z.1, Real.exp_pos _⟩).prod γ :=
    ProbabilityMeasure.continuous_prod.comp (hR.prodMk continuous_const)
  have h2 : Continuous fun z : ℝ × ℝ × ℝ =>
      (diracProba z).prod ((R ⟨Real.exp z.1, Real.exp_pos _⟩).prod γ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk h1)
  have h3 : Continuous fun z : ℝ × ℝ × ℝ =>
      ((diracProba z).prod ((R ⟨Real.exp z.1, Real.exp_pos _⟩).prod γ)).map
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => timeFitShape p q.1 q.2) :=
    (ProbabilityMeasure.continuous_map (timeFitShape_continuous p)).comp h2
  refine h3.congr fun z => ?_
  apply Subtype.ext
  change ((Measure.dirac z).prod
      ((R ⟨Real.exp z.1, Real.exp_pos _⟩ : Measure ℝ).prod (gaussianReal 0 1))).map
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => timeFitShape p q.1 q.2) =
    ((R ⟨Real.exp z.1, Real.exp_pos _⟩ : Measure ℝ).prod (gaussianReal 0 1)).map
      (timeFitShape p z)
  rw [Measure.dirac_prod,
    Measure.map_map (timeFitShape_continuous p).measurable measurable_prodMk_left]
  rfl

theorem timeFitLaw_atomless (p : ℝ) (h : ∀ u, NullSingletonClass (R u : Measure ℝ))
    (z : ℝ × ℝ × ℝ) : NullSingletonClass (timeFitLaw R p z : Measure ℝ) := by
  refine ⟨fun a => ?_⟩
  have hu := h ⟨Real.exp z.1, Real.exp_pos _⟩
  have hm := (timeFitShape_continuous_right p z).measurable (measurableSet_singleton a)
  change (((R ⟨Real.exp z.1, Real.exp_pos _⟩ : Measure ℝ).prod (gaussianReal 0 1)).map
    (timeFitShape p z)) {a} = 0
  rw [Measure.map_apply (timeFitShape_continuous_right p z).measurable
    (measurableSet_singleton a), Measure.prod_apply_symm hm]
  have hz : ∀ y : ℝ, (R ⟨Real.exp z.1, Real.exp_pos _⟩ : Measure ℝ)
      ((fun x : ℝ => (x, y)) ⁻¹' (timeFitShape p z ⁻¹' {a})) = 0 := by
    intro y
    refine measure_mono_null
      (t := {(a - z.2.2 * y) / Real.exp z.2.1 + (Real.exp z.1)^p / (p+1)}) ?_
      (measure_singleton _)
    intro x hx
    have hx' : Real.exp z.2.1 * (x - (Real.exp z.1)^p / (p+1)) + z.2.2 * y = a := hx
    have he : Real.exp z.2.1 ≠ 0 := (Real.exp_pos _).ne'
    rw [Set.mem_singleton_iff, ← hx']
    field_simp
    ring
  simp only [hz, lintegral_zero]

end ParticleReview.Shrinking
