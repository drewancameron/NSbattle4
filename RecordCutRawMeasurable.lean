module

public import RecordCutJumpExpansion
public import FiniteJumpMeasurability

/-! # Borel measurability of the physical raw record and moving-cut vector after G5.24 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m l a : ℕ} {H : ℝ} {Ω κ ι : Type*} [Fintype ι]

/-- Extend a list of continuous coordinate paths by zeros at the omitted coordinates. -/
def optionalPathVector (i : ι → Option κ) (g : κ → C(ClockInterval H, ℝ)) :
    LimitPaths H ι :=
  ContinuousMap.pi (fun j => (i j).elim 0 g)

theorem measurable_optionalPathVector [MeasurableSpace Ω] (i : ι → Option κ)
    (g : Ω → κ → C(ClockInterval H, ℝ)) (hg : ∀ k, Measurable (fun ω => g ω k)) :
    Measurable (fun ω => optionalPathVector i (g ω)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply Measurable.of_eval
  intro j
  change Measurable (fun ω => ((i j).elim 0 (g ω)) t)
  cases i j with
  | none => exact measurable_const
  | some k => exact ContinuousMap.measurable_iff_eval.mp (hg k) t

omit [Fintype ι] in
theorem optional_recordCut_clockSum (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Option (Fin m ⊕ Fin l)) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) :
    (fun j => (i j).elim 0 (fun k => fluctuation M F n ω t (recordCutCoord k))) =
      optionalPathVector i (recordCutFixedTerm M F hH n ω) t +
      ∑ k : HorizonRecord n H, if t < recordShellClock M hH (horizonPosition M n H ω k)
        then optionalPathVector i (recordCutJumpTerm M F n k ω) t else 0 := by
  classical
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, ite_apply, Pi.zero_apply]
  cases hi : i j with
  | none => simp [optionalPathVector,hi]
  | some k => simpa [optionalPathVector,hi] using fluctuation_eq_clockSum M F hH n ω k t

/-- Measurability of the actual whole path for each row, including all tied
crossings and the assigned value at the right endpoint. -/
theorem measurable_recordCutRawPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : Fin a → Fin m ⊕ Fin l) (n : ℕ) : Measurable (recordCutRawPath M F hH i n) :=
  measurable_finiteJumpPath hH _ _ _ _
    (measurable_optionalPathVector (some ∘ i) _ (measurable_recordCutFixedTerm M F hH n))
    (fun k => measurable_optionalPathVector (some ∘ i) _ (measurable_recordCutJumpTerm M F n k))
    (fun k => (measurable_recordShellClock M hH).comp (measurable_horizonPosition M n k))
    (fun ω t => optional_recordCut_clockSum M F hH (some ∘ i) n ω t)

end NestedSampling
