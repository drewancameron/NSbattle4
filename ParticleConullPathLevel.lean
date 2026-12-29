module

public import ParticleConullPathClock
public import ParticleConullPathTransfer
public import ParticleConullPathScale
public import ParticleConullTransfer

/-! # Strict level paths on the target input law

Vary the requested external level while keeping the event cap fixed.
Both the raw reports and the interpolated observations use their actual
values on a miss. The order of the coordinates agrees with hitValue. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull

/-- The four choices in order are time, product survival, live mean and
product survival times the live mean. -/
structure TargetLevelTest (E : Type*) [MeasurableSpace E] where
  mark : E → ℝ
  measurable : Measurable mark
  bounded : ∃ C : ℝ, ∀ y, |mark y| ≤ C
  kind : Fin 4

namespace Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : Presentation S E) (F : Fin a → TargetLevelTest E) {B H : ℝ}

def liftLevel (f : TargetLevelTest E) : LevelTest d :=
  ⟨f.mark ∘ P.encode, f.measurable.comp P.measurable_encode,
    ⟨f.bounded.choose, fun _ => f.bounded.choose_spec _⟩, f.kind⟩

def targetLevelCentre (t : ℝ) (f : TargetLevelTest E) : ℝ :=
  let m := P.targetFluidMean t f.mark
  if f.kind = 0 then t else if f.kind = 1 then r t else if f.kind = 2 then m else r t * m

theorem targetLevelCentre_eq (t : ℝ) (f : TargetLevelTest E) :
    P.targetLevelCentre t f = hitCentre M t (P.liftLevel f).mark (P.liftLevel f).kind := by
  simp only [targetLevelCentre, P.targetFluidMean_eq _ f.measurable, hitCentre, liftLevel]
  rfl

theorem continuous_targetLevelCentre (f : TargetLevelTest E) :
    Continuous (fun t => P.targetLevelCentre t f) := by
  simp_rw [P.targetLevelCentre_eq]
  exact continuous_levelCentre M (P.liftLevel f)

theorem targetLevelCentre_lipschitz (f : TargetLevelTest E) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ClockInterval B,
      dist (P.targetLevelCentre s f) (P.targetLevelCentre t f) ≤ L * dist s t := by
  simp_rw [P.targetLevelCentre_eq]
  have := (abs_nonneg _).trans ((P.liftLevel f).bounded.choose_spec 0)
  exact ⟨_, by positivity, levelCentre_dist M (P.liftLevel f)⟩

def targetLevelValue (H : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (t : ℝ) (i : Fin a) : ℝ :=
  Real.sqrt (population n) *
    (P.targetHitValue H t (F i).mark (F i).kind n ζ - P.targetLevelCentre t (F i))

theorem finiteJumpExpansion_targetLevel (H : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    finiteJumpExpansion (fun ζ (t : ClockInterval B) => P.targetLevelValue F H n ζ t) := by
  let z := fun (k : ℕ) (ζ : TargetNoise M E n) (i : Fin a) =>
    let p := (1 - 1 / population n)^k
    let l := P.targetLiveMean n ζ k (F i).mark
    Real.sqrt (population n) * (if (F i).kind = 0 then k / population n
      else if (F i).kind = 1 then p else if (F i).kind = 2 then l else p * l)
  have hz (k) : Measurable (z k) := by
    apply Measurable.of_eval
    intro i
    have hl := P.measurable_targetLiveMean n k (F i).measurable
    dsimp only [z]
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact hl.const_mul _
    · exact (hl.const_mul _).const_mul _
  let p : LimitPaths B (Fin a) :=
    ⟨fun t i => Real.sqrt (population n) * P.targetLevelCentre t (F i),
      continuous_pi fun i => continuous_const.mul
        ((P.continuous_targetLevelCentre (F i)).comp continuous_subtype_val)⟩
  convert P.finiteJumpExpansion_targetHit H hB n z hz p using 1
  funext ζ t i
  rw [targetLevelValue, mul_sub]
  rfl

variable [MeasurableEq E]

theorem targetLevelValue_inputs_ae (hrev : S.Reversible) (H : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, P.targetLevelValue F H n (P.inputs n ω) =
      levelValue S (P.liftLevel ∘ F) H n ω := by
  filter_upwards [P.observations_ae hrev n] with ω hω
  funext t i
  rw [targetLevelValue, hω.2.2.2, P.targetLevelCentre_eq]
  rfl

/-- Interpolation uses the external level, with a singleton interval allowed. -/
theorem targetLevelPathCLT (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      PathLimit P.targetLaw B (P.targetLevelValue F H) (levelCov S (P.liftLevel ∘ F)) Q := by
  obtain ⟨Q,hQ⟩ := levelPathCLT S (P.liftLevel ∘ F) hrev hB hH
  exact ⟨Q, (PathLimit.of_scheduled hQ).transfer hB P.measurePreserving_inputs
    (P.targetLevelValue_inputs_ae F hrev H) (P.finiteJumpExpansion_targetLevel F H hB)⟩

theorem targetLevel_bias_covariance (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ζ t i => P.targetHitValue H t (F i).mark (F i).kind n ζ
    let D := fun t i => P.targetLevelCentre t (F i)
    let C := levelCov S (P.liftLevel ∘ F)
    ScaleLimits P.targetLaw B D C X ∧
    ScaleLimits P.targetLaw B D C (fun n ζ => polygon B (n+2) (X n ζ)) := by
  intro X D C
  obtain ⟨Q,hQ⟩ := P.targetLevelPathCLT F hrev hB hH
  exact PathLimit.scale X D hQ (fun i => P.targetLevelCentre_lipschitz (F i))

end Presentation
end ParticleReview.Conull
