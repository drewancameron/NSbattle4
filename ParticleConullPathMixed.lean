module

public import ParticleConullPathLevel
public import ParticleConullPathTotal
public import ParticleJointPath

/-! # Joint paths of strict reports and exact completed signed totals

Each entry uses the same physical trajectory. A level slot searches up to
the shared cap. A total slot uses just the events completed by its argument.
The two families of jumps are combined before passing to the vector limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull

inductive TargetPathTest (E : Type*) [MeasurableSpace E]
  | level (f : TargetLevelTest E)
  | total (g : E → ℝ) (hg : Measurable g) (bg : ∃ C : ℝ, ∀ y, |g y| ≤ C)

variable {E : Type*} [MeasurableSpace E]

namespace TargetPathTest

private def levels : TargetPathTest E → TargetLevelTest E
  | .level f => f
  | .total .. => ⟨fun _ => 0,measurable_const,⟨0,fun _ => abs_zero.le⟩,2⟩

private def totals : TargetPathTest E → E → ℝ
  | .level _ => fun _ => 0
  | .total g _ _ => g

private theorem measurable_totals (q : TargetPathTest E) : Measurable q.totals := by
  cases q with
  | level => exact measurable_const
  | total _ hg _ => exact hg

end TargetPathTest

namespace Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M}
    (P : Presentation S E) (F : Fin a → TargetPathTest E) {B H : ℝ}

def liftPath : TargetPathTest E → PathTest d
  | .level f => .level (P.liftLevel f)
  | .total g hg bg => .total (g ∘ P.encode) (hg.comp P.measurable_encode)
      ⟨bg.choose,fun _ => bg.choose_spec _⟩

def targetPathObservation (H : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (t : ℝ) :
    TargetPathTest E → ℝ
  | .level f => P.targetHitValue H t f.mark f.kind n ζ
  | .total g _ _ => P.targetTotalAt t g n ζ

def targetPathCentre (t : ℝ) : TargetPathTest E → ℝ
  | .level f => P.targetLevelCentre t f
  | .total g _ _ => ∫ y, g y ∂P.prior

theorem targetPathCentre_lipschitz (q : TargetPathTest E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ClockInterval B,
      dist (P.targetPathCentre s q) (P.targetPathCentre t q) ≤ L * dist s t := by
  cases q with
  | level f => exact P.targetLevelCentre_lipschitz f
  | total => exact ⟨0,le_rfl,fun s t => by simp [targetPathCentre]⟩

def targetPathValue (H : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (t : ℝ) (i : Fin a) : ℝ :=
  Real.sqrt (population n) *
    (P.targetPathObservation H n ζ t (F i) - P.targetPathCentre t (F i))

theorem finiteJumpExpansion_targetPath (H : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    finiteJumpExpansion (fun ζ (t : ClockInterval B) => P.targetPathValue F H n ζ t) := by
  let L := fun i => (F i).levels
  let T := fun i => (F i).totals
  have hl := P.finiteJumpExpansion_targetLevel L H hB n
  have ht := P.finiteJumpExpansion_targetTotal T (fun i => (F i).measurable_totals) hB n
  convert hl.add ht using 1
  funext ζ t i
  simp only [Pi.add_apply, targetPathValue, targetLevelValue, targetTotalValue, L, T]
  cases F i with
  | level =>
    simp [TargetPathTest.totals, TargetPathTest.levels, targetPathObservation,
      targetPathCentre, targetTotalAt, targetLiveMean]
  | total =>
    simp [TargetPathTest.totals, TargetPathTest.levels, targetPathObservation,
      targetPathCentre, targetHitValue, targetLevelCentre, targetFluidMean, targetLiveMean]

variable [MeasurableEq E]

theorem targetPathValue_inputs_ae (hrev : S.Reversible) (H : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, P.targetPathValue F H n (P.inputs n ω) =
      jointPathValue S (P.liftPath ∘ F) H n ω := by
  filter_upwards [P.observations_ae hrev n] with ω hω
  funext t i
  simp only [targetPathValue, jointPathValue, Function.comp_apply]
  cases F i with
  | level f =>
    rw [targetPathObservation, targetPathCentre, hω.2.2.2, P.targetLevelCentre_eq]
    rfl
  | total g hg bg =>
    rw [targetPathObservation, targetPathCentre, hω.2.2.1, prior,
      integral_map P.measurable_encode.aemeasurable hg.aestronglyMeasurable]
    rfl

/-- One vector law retains the mixed level and total covariances. -/
theorem targetJointPathCLT (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      PathLimit P.targetLaw B (P.targetPathValue F H) (jointPathCov S (P.liftPath ∘ F)) Q := by
  obtain ⟨Q,hQ⟩ := jointPathCLT S (P.liftPath ∘ F) hrev hB hH
  exact ⟨Q, (PathLimit.of_scheduled hQ).transfer hB P.measurePreserving_inputs
    (P.targetPathValue_inputs_ae F hrev H) (P.finiteJumpExpansion_targetPath F H hB)⟩

theorem targetJointPath_bias_covariance (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ζ t i => P.targetPathObservation H n ζ t (F i)
    let D := fun t i => P.targetPathCentre t (F i)
    let C := jointPathCov S (P.liftPath ∘ F)
    ScaleLimits P.targetLaw B D C X ∧
    ScaleLimits P.targetLaw B D C (fun n ζ => polygon B (n+2) (X n ζ)) := by
  intro X D C
  obtain ⟨Q,hQ⟩ := P.targetJointPathCLT F hrev hB hH
  exact PathLimit.scale X D hQ (fun i => P.targetPathCentre_lipschitz (F i))

end Presentation
end ParticleReview.Conull
