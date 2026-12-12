module

public import RecordCutRawMeasurable
public import StepObservationPaths

/-! # Whole-path measurability of the physical challenge vector

One set of clocks handles simultaneous shell crossings and completed events.
The vector includes both cutoff clocks, the live averages and total evidence.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ} {ι : Type*} [Fintype ι]

def recordCutSlot : Coord m l → Option (Fin m ⊕ Fin l)
  | .record j => some (.inl j)
  | .cut j => some (.inr j)
  | _ => none

theorem finiteJumpExpansion_fluctuation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Coord m l) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) j =>
      fluctuation M F n ω t (i j)) := by
  let s := recordCutSlot ∘ i
  let X := fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) j =>
    (s j).elim 0 (fun k => fluctuation M F n ω t (recordCutCoord k))
  have hx : finiteJumpExpansion X :=
    ⟨HorizonRecord n H, inferInstance, _, _, _,
      measurable_optionalPathVector s _ (measurable_recordCutFixedTerm M F hH n),
      fun k => measurable_optionalPathVector s _ (measurable_recordCutJumpTerm M F n k),
      fun k => (measurable_recordShellClock M hH).comp (measurable_horizonPosition M n k),
      optional_recordCut_clockSum M F hH s n⟩
  convert hx.add (finiteJumpExpansion_stepFluctuation M F hH i n) using 1
  funext ω t j
  change fluctuation M F n ω t (i j) =
    (recordCutSlot (i j)).elim 0 _ + stepFluctuation M F n ω t (i j)
  cases i j <;> simp [recordCutSlot,stepFluctuation,recordCutCoord]

/-- The actual unmodified path for all coordinates in every row. -/
def samplerRawPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ) :
    Noise M.toSamplerData n → DPath H (Coord m l) :=
  (finiteJumpExpansion_fluctuation M F hH id n).path

@[simp] theorem samplerRawPath_apply (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (samplerRawPath M F hH n ω).val t = fluctuation M F n ω t := rfl

theorem measurable_samplerRawPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ) :
    Measurable (samplerRawPath M F hH n) :=
  (finiteJumpExpansion_fluctuation M F hH id n).measurable_path hH

end NestedSampling
