module

public import ParticleRawSourceLaw
public import ParticleRawSourceApproxSup
public import ParticleRawFullError
public import ParticleRawExtended
public import ParticleRawJointMoments
public import ParticleRawObservationScale
import PolygonProjectionTransfer
import MassRegularity

/-! # Joint path laws for the adaptive sampler and its oracle

Project a single enlarged record list twice, first to the live leaves
and then to all requested coordinates. The same continuous approximation
controls vector J₁, the uniform polygons and the extended evidence law.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ}

structure RawJointPaths {M : Model d} (A : AdaptiveRule M) (κ : ℝ) (F : Tests M m l) (H : ℝ)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop where
  positive : A.PositiveCutoffs
  raw : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (A.scaled F) pathValue
  polygonal : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
    (fun n ω => polygon H (n+2) (A.scaled F n ω)) pathValue
  rawMoments : RawJointPathMoments M κ F H (A.scaled F) ν
  polygonMoments : RawJointPathMoments M κ F H (fun n ω => polygon H (n+2) (A.scaled F n ω)) ν
  evidence : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (A.extended F) (withEvidenceLimit M F)
  observation : RawObservationLimits A κ F H
  companions : RawCompanions A F H

variable {M : Model d} {κ H : ℝ} {A : AdaptiveRule M} (F : Tests M m l)

/-- The uniform error holds at all times on the physical row itself.
The Gaussian limit is fixed independently of the rule A. -/
def RawApproximation (A : AdaptiveRule M) (F : Tests M m l) (H : ℝ)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop :=
  ∃ X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l),
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure ∧
    (∀ n, Measurable (X n)) ∧ ∃ E : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (E n)) ∧ RowL2 M E ∧
      ∀ n ω (t : ClockInterval H), ‖A.scaled F n ω t - X n ω t‖ ≤ E n ω

theorem rawApproximation_of_source (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    {Q : ProbabilityMeasure (LimitPaths H (Fin ((m+1)+l)))}
    (hp : A.RawPhysicalPathCLT κ (rawSourceTests M F) Q) :
    let R := Q.map (recordCutLiveProjectionPath M (evidenceTests M F) hH (Fin.natAdd (m+1)))
    RawApproximation A F H (R.map (fullObservationProjection M F hH)) := by
  intro R
  let P := rawSourcePolygon M F A hH
  let L := fullObservationProjection M F hH
  have h := (rawSourcePolygon_tendsto M F A hH hp).continuous_comp L.continuous
  obtain ⟨E,hm,hi,ht,hclose⟩ := raw_full_error A F hκ hH hA P
    (rawSourcePolygon_raw_error M F A hκ hH hA)
  refine ⟨fun n => L ∘ P n, ⟨h.forall_aemeasurable,measurable_id.aemeasurable,?_⟩,
    fun n => L.continuous.measurable.comp (measurable_rawSourcePolygon M F A hH n),
    E,hm,⟨hi,ht⟩,hclose⟩
  simpa only [R,P,L,Function.comp_id,ProbabilityMeasure.toMeasure_map,Measure.map_id] using h.tendsto

theorem rawJointPaths_of_approximation (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hg : RawGaussianLaw M κ F H ν) (ha : RawApproximation A F H ν) :
    RawJointPaths A κ F H ν := by
  obtain ⟨X,hX,hmX,E,hmE,⟨hiE,htE⟩,hclose⟩ := ha
  have hp := tendstoInDistribution_polygon_of_uniform_L2 hX hmX (Y := A.scaled F)
    (fun n t ht i => (measurable_pi_apply i).comp
      ((A.finiteJumpExpansion_scaled F hH n).measurable_value ⟨t,ht⟩))
    hmE hiE htE hclose
  obtain ⟨hrm,hpm⟩ := raw_fullObservation_pathMoments A F hH (raw_moments_both M hκ hH hA)
    ν hg X hX hmX E hmE hiE htE hclose hp
  refine ⟨?_,?_,?_,hrm,hpm,raw_extended_j1Weak A F hH ν X hX E hiE htE hclose,
    rawObservationLimits_of_moments hrm,rawCompanions F hκ hH hA⟩
  · rcases hA with rfl | rfl
    · exact rawRule_positiveCutoffs M κ
    · exact rawOracleRule_positiveCutoffs M hκ
  · refine ⟨A.scaledRawPath F hH,continuousDPath,fun _ => ae_of_all _ (fun _ _ => rfl),
      ae_of_all _ (fun w t => ?_),inferInstance,inferInstance,?_⟩
    · simp [continuousDPath,pathValue,t.2]
    · exact tendstoInDistribution_DPath_of_uniform_L2 hX (A.measurable_scaledRawPath F hH)
        hiE htE hclose
  · refine ⟨A.scaledPolygonPath F H,id,fun _ => ae_of_all _ (fun _ _ => rfl),
      ae_of_all _ (fun w t => ?_),inferInstance,inferInstance,hp⟩
    simp [pathValue,t.2]

/-- The same witness will be evaluated at the strict stopping time. -/
theorem rawJointPaths_with_approximation (hκ : 0 < κ) (hH : 0 ≤ H) :
    massRegular M ∧ RawBackwardRegular M κ H ∧ RawCovarianceRegular M κ F H ∧
    ∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)), RawGaussianLaw M κ F H ν ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        RawJointPaths A κ F H ν ∧ RawApproximation A F H ν := by
  obtain ⟨Q,_,hc,hg,both⟩ := exists_rawSource_law M F hκ hH
  refine ⟨massRegular_of_model M,rawBackwardRegular M hκ H,hc,_,hg,fun A hA => ?_⟩
  have ha := rawApproximation_of_source F hκ hH hA (both A hA)
  exact ⟨rawJointPaths_of_approximation F hκ hH hA hg ha,ha⟩

end ParticleReview
