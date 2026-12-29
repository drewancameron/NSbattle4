module

public import ParticleRawGrowth
public import ParticleRawPhysicalScale
public import ParticleRawRecordMoments
public import ParticleRawVector
import Mathlib.Tactic.FinCases

/-! # Self-tuned Gaussian proposals on the original rows

At each fixed horizon both methods have the same Gaussian limits with
moments. The empirical covariance uses the actual survivors and only
falls back to the identity at singularity. The matrix below uses strict
clearance and relative survival, including the cap on every miss. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} (M : Model d) {κ H b : ℝ}

theorem commonRawGaussianRecordPathLaw_with_moments (hκ : 0 < κ) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      (∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0
          (fun u v => rawXiCov M κ (t u) (f (i u)) (t v) (f (i v)))) ∧
      ∀ S : AdaptiveRule M, S = rawRule M κ ∨ S = rawOracleRule M κ →
        TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
          S.fixedRecordPath n hH (hf i) (bf i) ω)) atTop id (runLaw M.toSamplerData) Q.toMeasure ∧
        ProjectedPathMoments H (runLaw M.toSamplerData)
          (fun n ω t i => S.centeredRecord n ω t (f i)) Q
          (fun s i t j => rawXiCov M κ s (f i) t (f j)) :=
  commonRawGaussianRecordPathLaw_of_moments M hκ hH (raw_moments M hκ hH) f hf bf

theorem commonRawGaussianPhysicalPathLaw_with_moments (hκ : 0 < κ)
    (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawPhysicalEvaluations M κ F Q ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        A.RawPhysicalPathCLT κ F Q :=
  commonRawGaussianPhysicalPathLaw_of_moments M hκ hH (raw_moments M hκ hH) F

theorem commonRawGaussianReportLaw_with_moments (hκ : 0 < κ)
    (hH : 0 ≤ H) (F : Fin a → AdaptiveReport d H) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RawReportLaw M κ F Q ∧ ∀ S : AdaptiveRule M, S = rawRule M κ ∨ S = rawOracleRule M κ →
        S.RawReportCLT κ F Q :=
  commonRawGaussianReportLaw_of_moments M hκ hH (raw_moments M hκ hH) F

theorem raw_clockCovariance (hκ : 0 < κ) (hb : b ∈ Ico 0 H) :
    (rawRule M κ).RawClockCovariance κ H b :=
  raw_clockCovariance_of_moments M hκ hb (raw_moments M hκ (hb.1.trans hb.2.le))

/-- Population limit on either sampler. The coordinates are current and
revealed log clocks, capped clearance time and relative survival. -/
theorem raw_clockMatrix (hκ : 0 < κ) (hb : b ∈ Ico 0 H) (S : AdaptiveRule M)
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ) :
    let v : Fin 4 → ℝ := ![1,1,-1,1]
    Tendsto (fun n => Matrix.of fun i j : Fin 4 => population n *
      covariance (fun ω => S.clockVector H b n ω i.castSucc)
        (fun ω => S.clockVector H b n ω j.castSucc) (runLaw M.toSamplerData n))
      atTop (𝓝 (rawGaussianVariance M κ b • Matrix.vecMulVec v v)) := by
  intro v
  have h := S.rawClockCovariance_of_moments hκ hb hS
    (raw_moments_both M hκ (hb.1.trans hb.2.le) hS)
  have he (i : Fin 4) : rawClockSigns i.castSucc = v i := by
    fin_cases i <;> rfl
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hij := h i.castSucc j.castSucc
  rw [he, he, mul_assoc] at hij
  exact hij

end ParticleReview
