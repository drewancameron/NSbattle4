module

public import ParticleRawJointPaths
public import ParticleRawGapLLN
public import ParticleRawStop
public import ParticleRawRandomTime
public import ParticleRawLikelihood
import EvidenceProjection
import EvidenceCentre

/-! # The adaptive joint central limit theorem

The continuous Gaussian law is chosen before the physical algorithm.
Each rule uses its own actual observations, strict post-replacement
stopping index and exact volume differences under the original row law.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ}

structure RawConclusions {M : Model d} (A : AdaptiveRule M) (κ : ℝ)
    (F : Tests M m l) (H : ℝ) (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop
    extends RawJointPaths A κ F H ν where
  stopped : RawStopped A κ F H

variable {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

/-- Restrict the uniform gap estimate to completed grid events. -/
theorem raw_gapConsistent (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) (δ : ℝ) :
    A.GapConsistent δ H := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (raw_gap_lln M hκ hH hA δ ε hε) (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨k,hk,he⟩
  refine ⟨⟨k / population n, by unfold population; positivity, hk⟩,?_⟩
  dsimp only
  rw [completed_grid]
  exact he

/-- The actual evidence is read at the first strict hit. Only the proof
of the weak limit needs the fluid crossing to lie before the horizon. -/
theorem rawStopped_of_approximation (F : Tests M m l) (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (hg : RawGaussianLaw M κ F H ν) (ha : RawApproximation A F H ν) :
    RawStopped A κ F H := by
  intro δ hδ
  obtain ⟨t,ht,heq,hu⟩ := exists_unique_evidenceCrossing M hδ
  have hm (n) : AEMeasurable (fun ω => A.hitIndex n ω δ) (runLaw M.toSamplerData n) :=
    (A.measurable_hitIndex n δ).aemeasurable
  refine ⟨t,ht,heq,hu,hm,A.hitExists_of_pos hδ,fun htH => ?_⟩
  have hc := fun (ε : ℝ) (hε : 0 < ε) =>
    A.hitIndex_consistent hδ ht htH heq (raw_gapConsistent hκ hH hA δ) hε
  obtain ⟨X,hX,hmX,E,_,hE,hclose⟩ := ha
  refine ⟨hc,raw_stopped_evidence_clt M F A ⟨ht,htH⟩ hc ν hg X hX hmX E hE ?_⟩
  exact fun n ω t => (norm_le_pi_norm (A.scaled F n ω t - X n ω t) .evidence).trans (hclose n ω t)

/-- One centred Gaussian law with the time-dependent oracle covariance
works for both survivor tuning and the deterministic oracle. The original
test family and every finite nonnegative horizon are allowed. -/
theorem adaptiveGeneralJointCLT (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ)
    (hκ : 0 < κ) (hH : 0 ≤ H) :
    massRegular M ∧ RawBackwardRegular M κ H ∧ RawCovarianceRegular M κ F H ∧
    ∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)), RawGaussianLaw M κ F H ν ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        RawConclusions A κ F H ν := by
  obtain ⟨hm,hb,hc,ν,hg,both⟩ := rawJointPaths_with_approximation F hκ hH
  refine ⟨hm,hb,hc,ν,hg,fun A hA => ?_⟩
  obtain ⟨hp,ha⟩ := both A hA
  exact ⟨hp,rawStopped_of_approximation F hκ hH hA hg ha⟩

end ParticleReview
