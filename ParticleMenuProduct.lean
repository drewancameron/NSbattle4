module

public import ParticleRandomRankKernel

/-! # Redrawing one coordinate of a product prior

On a product state space with prior `μ.prod ν`, one physical move redraws a
single coordinate exactly from its own prior and holds the other coordinate
fixed. Each move is reversible for the product prior. The flux from `A` to
`B` integrates the product of the two section masses along the fixed
coordinate, which is symmetric in `A` and `B`. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Menu
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- Redraw the first coordinate from `μ` and keep the second. -/
def redrawFst (μ : Measure E) : Kernel (E × F) (E × F) :=
  Kernel.const _ μ ×ₖ Kernel.deterministic Prod.snd measurable_snd

/-- Redraw the second coordinate from `ν` and keep the first. -/
def redrawSnd (ν : Measure F) : Kernel (E × F) (E × F) :=
  Kernel.deterministic Prod.fst measurable_fst ×ₖ Kernel.const _ ν

variable (μ : Measure E) (ν : Measure F)

instance [IsProbabilityMeasure μ] : IsMarkovKernel (redrawFst (F := F) μ) := by
  unfold redrawFst; infer_instance

instance [IsProbabilityMeasure ν] : IsMarkovKernel (redrawSnd (E := E) ν) := by
  unfold redrawSnd; infer_instance

/-- The two coordinate redraws as one Boolean menu: `true` redraws the first
coordinate and `false` redraws the second. -/
def axis (b : Bool) : Kernel (E × F) (E × F) := bif b then redrawFst μ else redrawSnd ν

@[simp] theorem axis_true : axis μ ν true = redrawFst μ := rfl

@[simp] theorem axis_false : axis μ ν false = redrawSnd ν := rfl

instance [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (b : Bool) :
    IsMarkovKernel (axis μ ν b) := by
  cases b
  · exact inferInstanceAs (IsMarkovKernel (redrawSnd ν))
  · exact inferInstanceAs (IsMarkovKernel (redrawFst μ))

theorem redrawFst_apply [SFinite μ] (p : E × F) {B : Set (E × F)} (hB : MeasurableSet B) :
    redrawFst μ p B = μ ((fun x => (x, p.2)) ⁻¹' B) := by
  rw [redrawFst, Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply,
    Measure.prod_dirac, Measure.map_apply measurable_prodMk_right hB]

theorem redrawSnd_apply [SFinite ν] (p : E × F) {B : Set (E × F)} (hB : MeasurableSet B) :
    redrawSnd ν p B = ν (Prod.mk p.1 ⁻¹' B) := by
  rw [redrawSnd, Kernel.prod_apply, Kernel.const_apply, Kernel.deterministic_apply,
    Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB]

/-- The flux of the first-coordinate redraw, by Fubini over the sections at fixed `y`. -/
theorem redrawFst_flux [SFinite μ] [SFinite ν] {A B : Set (E × F)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ p in A, redrawFst μ p B ∂μ.prod ν) =
      ∫⁻ y, μ ((fun x => (x, y)) ⁻¹' A) * μ ((fun x => (x, y)) ⁻¹' B) ∂ν := by
  rw [← lintegral_indicator hA,
    lintegral_prod_symm _ (((redrawFst μ).measurable_coe hB).indicator hA).aemeasurable]
  refine lintegral_congr fun y => ?_
  have he : (fun x : E => A.indicator (fun p => redrawFst μ p B) (x, y)) =
      ((fun x => (x, y)) ⁻¹' A).indicator (fun _ => μ ((fun x => (x, y)) ⁻¹' B)) := by
    funext x
    by_cases hx : (x, y) ∈ A
    · rw [indicator_of_mem hx, indicator_of_mem (by exact hx), redrawFst_apply μ _ hB]
    · rw [indicator_of_notMem hx, indicator_of_notMem (by exact hx)]
  rw [he, lintegral_indicator_const (measurable_prodMk_right hA), mul_comm]

/-- The flux of the second-coordinate redraw, by Fubini over the sections at fixed `x`. -/
theorem redrawSnd_flux [SFinite ν] {A B : Set (E × F)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ p in A, redrawSnd ν p B ∂μ.prod ν) =
      ∫⁻ x, ν (Prod.mk x ⁻¹' A) * ν (Prod.mk x ⁻¹' B) ∂μ := by
  rw [← lintegral_indicator hA,
    lintegral_prod _ (((redrawSnd ν).measurable_coe hB).indicator hA).aemeasurable]
  refine lintegral_congr fun x => ?_
  have he : (fun y : F => A.indicator (fun p => redrawSnd ν p B) (x, y)) =
      (Prod.mk x ⁻¹' A).indicator (fun _ => ν (Prod.mk x ⁻¹' B)) := by
    funext y
    by_cases hy : (x, y) ∈ A
    · rw [indicator_of_mem hy, indicator_of_mem (by exact hy), redrawSnd_apply ν _ hB]
    · rw [indicator_of_notMem hy, indicator_of_notMem (by exact hy)]
  rw [he, lintegral_indicator_const (measurable_prodMk_left hA), mul_comm]

theorem redrawFst_reversible [SFinite μ] [SFinite ν] : (redrawFst μ).IsReversible (μ.prod ν) := by
  intro A B hA hB
  rw [redrawFst_flux μ ν hA hB, redrawFst_flux μ ν hB hA]
  exact lintegral_congr fun _ => mul_comm _ _

theorem redrawSnd_reversible [SFinite ν] : (redrawSnd ν).IsReversible (μ.prod ν) := by
  intro A B hA hB
  rw [redrawSnd_flux μ ν hA hB, redrawSnd_flux μ ν hB hA]
  exact lintegral_congr fun _ => mul_comm _ _

theorem axis_reversible [SFinite μ] [SFinite ν] (b : Bool) :
    (axis μ ν b).IsReversible (μ.prod ν) := by
  cases b
  · exact redrawSnd_reversible μ ν
  · exact redrawFst_reversible μ ν

end ParticleReview.Menu
