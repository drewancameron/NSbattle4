module

public import ParticleRawJointDefs
public import ParticleRawVariance
public import FullObservationProjection
public import InitialObservationCLT

/-! # A single record and moving-cut input for the full adaptive projection

The first record is the auxiliary likelihood. The remaining records and
all the cuts retain their given order, including repeated and constant marks.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set
namespace ParticleReview
variable {d m l : ℕ} (M : Model d) (F : Tests M m l)

def rawSourceTests (j : Fin ((m+1)+l)) : PhysicalTest d :=
  let G := evidenceTests M F
  match fullSourceList m l j with
  | .inl i => .recordCut ⟨G.record i, (G.record_measurable_bounded i).1,
      (G.record_measurable_bounded i).2, false⟩
  | .inr i => .recordCut ⟨G.base i, (G.continuous_base i).measurable, G.bounded_base i, true⟩

theorem rawSourceTests_value (A : AdaptiveRule M) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (j : Fin ((m+1)+l)) :
    A.physicalValue (rawSourceTests M F) n ω t j =
      A.scaled (evidenceTests M F) n ω t (recordCutCoord (fullSourceList m l j)) := by
  unfold AdaptiveRule.physicalValue AdaptiveRule.physicalObservation rawSourceTests
  cases fullSourceList m l j with
  | inl => rfl
  | inr i =>
    change Real.sqrt (population n) * (A.recordAt n ω t (cutTest M (r t) (F.base i)) -
      fluidRecordMean M t (cutTest M (r t) (F.base i))) = _
    rw [fluidRecordMean_cutTest]
    rfl

theorem rawSourceTests_cov (κ s : ℝ) (i : Fin ((m+1)+l)) (t : ℝ) (j : Fin ((m+1)+l)) :
    rawPhysicalCov M κ s (rawSourceTests M F i) t (rawSourceTests M F j) =
      rawJointCov M κ (evidenceTests M F) s (recordCutCoord (fullSourceList m l i))
        t (recordCutCoord (fullSourceList m l j)) := by
  unfold rawPhysicalCov rawSourceTests
  cases fullSourceList m l i <;> cases fullSourceList m l j <;>
    simp only [PhysicalTest.weight,one_mul] <;> rfl

end ParticleReview
