module

public import ParticleAdaptiveVolterra
public import ParticleAdaptiveBand
public import ParticleAdaptiveDrivingTightness
public import JointRecordSourceFiniteCLT
public import FixedRecordPathCLT

/-! # Gaussian record limits from the oracle drift comparison

G2T.49–50 use the deterministic oracle in both covariance slots.
G4.65–68 transfer these marginals by the row L² comparison and identify
the continuous path law using tightness on the physical rows. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d p : ℕ} (M : Model d) (c₀ c₁ κ : ℝ) {H : ℝ}

/-- The same matrix is used for both rules. Entries retain the initial covariance
and integrate the innovation covariance up to the earlier terminal time. -/
def oracleXiCovMatrix (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => oracleXiCov M c₀ c₁ κ (t i) (f i) (t j) (f j)

namespace AdaptiveRule
variable {M} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
    (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- G2T.50. The completed innovations are tested at their right endpoints. -/
theorem backwardNoise_vector_clt (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.backwardNoise c₀ c₁ κ (t i) (f i) n ω)) atTop id (runLaw M.toSamplerData)
      (multivariateGaussian 0 (oracleXiCovMatrix M c₀ c₁ κ t f)) := by
  have h i := oracleBackward_testCurve_on_horizon M c₀ c₁ κ (t i) (f i) (hf i) (bf i)
  exact S.generalDrivingNoise_vector_clt W E hsel hH t
    (fun i => oracleBackward M c₀ c₁ κ 0 (t i) (f i))
    (fun i s => oracleBackward M c₀ c₁ κ s (t i) (f i))
    (fun i => (h i).1 0 ⟨le_rfl,hH⟩)
    (fun i => .of_bound ((h i).1 0 ⟨le_rfl,hH⟩).aestronglyMeasurable _
      (ae_of_all _ ((h i).2.1.choose_spec 0 ⟨le_rfl,hH⟩))) h

variable (hlocal : ∀ {g : Point d → ℝ}, Measurable g → ∀ {B : ℝ}, (∀ x, |g x| ≤ B) →
    S.LocalDriftConvergence c₀ c₁ κ H g)
include hlocal

/-- G4.66–67 for arbitrary mixed time-coordinate evaluations on one physical row. -/
theorem centeredRecord_vector_clt_of_local (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.centeredRecord n ω (t i) (f i))) atTop id (runLaw M.toSamplerData)
      (multivariateGaussian 0 (oracleXiCovMatrix M c₀ c₁ κ t f)) := by
  have hx n i : Measurable (S.backwardNoise c₀ c₁ κ (t i) (f i) n) :=
    S.measurable_backwardNoise_param c₀ c₁ κ n measurable_id measurable_const
      (f := fun _ => f i) ((hf i).comp measurable_snd) (fun _ => bf i)
  have hy n i : Measurable (fun ω => S.centeredRecord n ω (t i) (f i)) :=
    S.measurable_centeredRecord_param n measurable_id measurable_const
      (f := fun _ => f i) ((hf i).comp measurable_snd)
  refine vector_clt_of_row_L2
    (x := fun n ω i => S.backwardNoise c₀ c₁ κ (t i) (f i) n ω)
    (y := fun n ω i => S.centeredRecord n ω (t i) (f i))
    (S.backwardNoise_vector_clt c₀ c₁ κ W E hsel hH t f hf bf) hx hy ?_
  intro i
  obtain ⟨B,hb⟩ := bf i
  refine ⟨fun n => ?_, S.recordComparisonError_tendsto_of_local c₀ c₁ κ W E hsel hlocal
    (t i).2 (hf i) hb⟩
  exact .of_bound ((hy n i).sub (hx n i)).aestronglyMeasurable _ (ae_of_all _ fun ω =>
    (abs_sub ..).trans (add_le_add (S.abs_centeredRecord_le n ω (t i).2.1 (hf i) hb)
      (S.abs_backwardNoise_le c₀ c₁ κ n ω (t i).2 hb)))

/-- G4.68. The supremum topology includes the final partially observed cell. -/
theorem fixedRecordPath_clt_of_local {a : ℕ} (hH : 0 ≤ H)
    (g : Fin a → Point d → ℝ) (hg : ∀ i, Measurable (g i))
    (bg : ∀ i, ∃ B : ℝ, ∀ x, |g i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        S.fixedRecordPath n hH (hg i) (bg i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (oracleXiCovMatrix M c₀ c₁ κ t (g ∘ i)) := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (oracleXiCovMatrix M c₀ c₁ κ t (g ∘ i)), inferInstance⟩
  obtain ⟨Q,hQ,he⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => S.fixedRecordPath n hH (hg i) (bg i) ω)
    (fun n i => S.measurable_fixedRecordPath n hH (hg i) (bg i))
    (fun i => S.isTightMeasureSet_fixedRecordPath W E hsel hH (hg i) (bg i)) L
    (fun _ t i => S.centeredRecord_vector_clt_of_local c₀ c₁ κ W E hsel hlocal hH t
      (g ∘ i) (fun j => hg (i j)) (fun j => bg (i j)))
  exact ⟨Q,hQ,fun p t i => congrArg Subtype.val (he p t i)⟩

end AdaptiveRule

/-- Positivity is needed to interpret the Gaussian's parameter as its covariance,
including for repeated tests and singular matrices. -/
theorem oracleXiCovMatrix_posSemidef {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hH : 0 ≤ H)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (oracleXiCovMatrix M c C κ t f).PosSemidef := by
  let R := oracleRule M c C κ
  obtain ⟨_,hd⟩ := R.driftBound (clippedFamily M hc hcC hH)
    (oracleEnvelope M hc hcC κ hH) (oracleSelects M hc hcC κ hH) hH
  have h i := oracleBackward_testCurve_on_horizon M c C κ (t i) (f i) (hf i) (bf i)
  exact R.generalDrivingCovMatrix_posSemidef_of_drift hd hH t
    (fun i => oracleBackward M c C κ 0 (t i) (f i))
    (fun i s => oracleBackward M c C κ s (t i) (f i))
    (fun i => (h i).1 0 ⟨le_rfl,hH⟩)
    (fun i => .of_bound ((h i).1 0 ⟨le_rfl,hH⟩).aestronglyMeasurable _
      (ae_of_all _ ((h i).2.1.choose_spec 0 ⟨le_rfl,hH⟩))) h

end ParticleReview
