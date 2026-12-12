module

public import SamplerRawPaths
public import EvidenceCentre

/-! # The extended raw path for the dead, remainder and total observations

Duplicate the total coordinate in the three new slots. Subtract the
centered remainder from the dead slot and the centered dead contribution
from the remainder slot, using exactly the completed-event grid. The expanded
family includes both copies of the grid. A single time change aligns all
crossings of the extended vector (Borel assertion after G5.24).
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

private def evidenceOffset (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    Coord m l ⊕ EvidencePart → ℝ
  | .inr .dead => -Real.sqrt (population n) * liveRemainder M.toSamplerData n ω k
  | .inr .remainder => -Real.sqrt (population n) * deadSum M.toSamplerData n ω k
  | _ => 0

private def evidenceOffsetCentre (M : Model d) (n : ℕ) (t : ℝ) :
    Coord m l ⊕ EvidencePart → ℝ
  | .inr .dead => -Real.sqrt (population n) * remainderCentre M t
  | .inr .remainder => -Real.sqrt (population n) * deadCentre M t
  | _ => 0

private theorem continuous_evidenceOffsetCentre (M : Model d) (n : ℕ)
    (j : Coord m l ⊕ EvidencePart) :
    Continuous fun t => evidenceOffsetCentre M n t j := by
  have hd : Continuous (deadCentre M) := by
    rw [show deadCentre M = fun t => M.evidence - remainderCentre M t from
      funext fun t => eq_sub_of_add_eq (deadCentre_add_remainderCentre M t)]
    exact continuous_const.sub (continuous_remainderCentre M)
  rcases j with _ | (_ | _ | _)
  · exact continuous_const
  · exact continuous_const.mul (continuous_remainderCentre M)
  · exact continuous_const.mul hd
  · exact continuous_const

private theorem finiteJumpExpansion_extend (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (n : ℕ)
    (h : finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H)
        (j : Coord m l ⊕ EvidencePart) => fluctuation M F n ω t
          (Sum.elim id (fun _ => .evidence) j))) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      withEvidence M F n ω t) := by
  let z : ℕ → Noise M.toSamplerData n → Coord m l ⊕ EvidencePart → ℝ := evidenceOffset M n
  have hz (k) : Measurable (z k) := by
    apply Measurable.of_eval
    rintro (_ | (_ | _ | _))
    · exact measurable_const
    · exact (measurable_liveRemainder M.toSamplerData n k).const_mul _
    · exact (measurable_deadSum M.toSamplerData n k).const_mul _
    · exact measurable_const
  let p : C(ClockInterval H, Coord m l ⊕ EvidencePart → ℝ) :=
    ⟨fun t => evidenceOffsetCentre M n t, continuous_pi fun j =>
      (continuous_evidenceOffsetCentre M n j).comp continuous_subtype_val⟩
  convert h.add (finiteJumpExpansion_completed n hH z hz p) using 1
  funext ω t j
  change withEvidence M F n ω t j =
    fluctuation M F n ω t (Sum.elim id (fun _ => .evidence) j) +
    (evidenceOffset M n (completed n t) ω j - evidenceOffsetCentre M n t j)
  rcases j with _ | (_ | _ | _) <;>
    simp [withEvidence, evidenceOffset, evidenceOffsetCentre, fluctuation, observation,
      centre, total] <;>
    rw [← deadCentre_add_remainderCentre M t] <;> ring

/-- The whole sampler and all three evidence parts have one joint finite
expansion, preserving the challenge weights and completed-event convention. -/
theorem finiteJumpExpansion_withEvidence (M : Model d) (F : Tests M m l)
    (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval H) =>
      withEvidence M F n ω t) :=
  finiteJumpExpansion_extend M F hH n
    (finiteJumpExpansion_fluctuation M F hH (Sum.elim id (fun _ : EvidencePart => .evidence)) n)

def withEvidenceRawPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ) :
    Noise M.toSamplerData n → DPath H (Coord m l ⊕ EvidencePart) :=
  (finiteJumpExpansion_withEvidence M F hH n).path

@[simp] theorem withEvidenceRawPath_apply (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    (withEvidenceRawPath M F hH n ω).val t = withEvidence M F n ω t := rfl

theorem measurable_withEvidenceRawPath (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) (n : ℕ) :
    Measurable (withEvidenceRawPath M F hH n) :=
  (finiteJumpExpansion_withEvidence M F hH n).measurable_path hH

end NestedSampling
