module

public import ParticleAdaptivePhysicalTest

/-! # Joint raw paths of records, moving cuts, physical masses and log clocks

Combine the strict shell clocks of the historical labels with the completed
event grid. A crossing at a grid time changes all affected coordinates of
the same vector, including any change at the terminal event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} (S : AdaptiveRule M) {H : ℝ}

private def rawMark : PhysicalTest d → RecordCutTest d
  | .recordCut f => f
  | _ => ⟨fun _ => 0,measurable_const,⟨0,fun _ => (abs_zero).le⟩,false⟩

private def gridValue (n k : ℕ) (ω : Noise M.toSamplerData n) : PhysicalTest d → ℝ
  | .recordCut _ => 0
  | .mass .current => S.currentMass n ω k
  | .mass .revealed => S.revealedMass n ω k
  | .logClock .current => -Real.log (S.currentMass n ω k)
  | .logClock .revealed => -Real.log (S.revealedMass n ω k)

private def gridCentre (t : ℝ) : PhysicalTest d → ℝ
  | .recordCut _ => 0
  | .mass _ => r t
  | .logClock _ => t

private theorem measurable_gridValue (n k : ℕ) (c : PhysicalTest d) :
    Measurable (fun ω => S.gridValue n k ω c) := by
  rcases c with _ | (_ | _) | (_ | _)
  · exact measurable_const
  · exact S.measurable_currentMass n k
  · exact S.measurable_revealedMass n k
  · exact (S.measurable_currentMass n k).log.neg
  · exact (S.measurable_revealedMass n k).log.neg

private theorem continuous_gridCentre (c : PhysicalTest d) :
    Continuous (fun t => gridCentre t c) := by
  cases c with
  | recordCut => exact continuous_const
  | mass => exact Real.continuous_exp.comp continuous_id.neg
  | logClock => exact continuous_id

variable (F : Fin a → PhysicalTest d)

/-- One finite family of crossing times supplies the raw path input to G5.62.
The record summand and the completed-event summand have complementary zero slots. -/
theorem finiteJumpExpansion_physical (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      S.physicalValue F n ω t) := by
  let z := fun k ω i => Real.sqrt (population n) * S.gridValue n k ω (F i)
  have hz (k) : Measurable (z k) :=
    Measurable.of_eval fun i => (S.measurable_gridValue n k (F i)).const_mul _
  let p : C(ClockInterval H, Fin a → ℝ) :=
    ⟨fun t i => Real.sqrt (population n) * gridCentre t (F i),
      continuous_pi fun i => continuous_const.mul
        ((continuous_gridCentre (F i)).comp continuous_subtype_val)⟩
  convert (S.finiteJumpExpansion_recordCut (rawMark ∘ F) hH n).add
    (finiteJumpExpansion_completed n hH z hz p) using 1
  funext ω t i
  change S.physicalValue F n ω t i =
    S.centeredRecord n ω t ((rawMark (F i)).test M t) +
      (Real.sqrt (population n) * S.gridValue n (completed n t) ω (F i) -
       Real.sqrt (population n) * gridCentre t (F i))
  have hzero : S.centeredRecord n ω t (fun _ => 0) = 0 := by
    simp [centeredRecord,recordAt,recordMean,liveMean,fluidRecordMean]
  unfold physicalValue physicalObservation
  rcases F i with f | (_ | _) | (_ | _) <;>
    simp [rawMark,gridValue,gridCentre,PhysicalTest.centre,cutoffAt,RecordCutTest.test,
      hzero,mul_sub]
  rw [centeredRecord,mul_sub]
  rfl

/-- The original vector, without interpolation of the cutoffs or their logs. -/
def physicalRawPath (hH : 0 ≤ H) (n : ℕ) : Noise M.toSamplerData n → DPath H (Fin a) :=
  (S.finiteJumpExpansion_physical F hH n).path

@[simp] theorem physicalRawPath_apply (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (S.physicalRawPath F hH n ω).val t = S.physicalValue F n ω t := rfl

theorem measurable_physicalRawPath (hH : 0 ≤ H) (n : ℕ) :
    Measurable (S.physicalRawPath F hH n) :=
  (S.finiteJumpExpansion_physical F hH n).measurable_path hH

/-- The time supremum of the vector norm is Borel, with the actual value
at H retained even when H is a jump time. -/
theorem measurable_physical_pathSup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (fun ω => pathSup H (S.physicalValue F n ω)) := by
  let X := fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) => S.physicalValue F n ω t
  let e := fun ω (s : ℝ) => ‖X ω (projIcc 0 H hH s)‖
  have hX : finiteJumpExpansion X := S.finiteJumpExpansion_physical F hH n
  have he : (fun ω => pathSup H (S.physicalValue F n ω)) = supError H e := by
    funext ω
    apply iSup_congr
    intro t
    simp only [e,X,projIcc_of_mem _ t.2,abs_norm]
  rw [he]
  apply measurable_supError_of_right hH
  · exact fun _ _ => (hX.measurable_value _).norm
  · intro ω _ _
    exact (hX.cadlag ω _).1.norm.comp continuous_projIcc.continuousWithinAt
      (fun _ h => monotone_projIcc hH h)
  · intro ω
    obtain ⟨B,hB⟩ := hX.bounded ω
    exact ⟨B,fun s _ => (abs_norm _).le.trans (hB (mem_range_self (projIcc 0 H hH s)))⟩

end ParticleReview.AdaptiveRule
