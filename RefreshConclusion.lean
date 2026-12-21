module

public import RefreshObservations
public import RefreshCovarianceRegularity

/-! # The joint path claim for an ordered refreshment schedule -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)

structure PathMoments (F : RefreshTests M S.moves m l) (H : ℝ)
    (W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop where
  finiteRow : ∀ n j : ℕ, Integrable (fun ω => pathSup H (W n ω) ^ j) (runLaw M.toSamplerData n)
  finiteLimit : ∀ j : ℕ, Integrable (fun w => pathSup H (pathValue w) ^ j) ν.toMeasure
  evenBound : ∀ k : ℕ, 0 < k → ∃ B : ℝ, ∀ n,
    (∫ ω, pathSup H (W n ω) ^ (2*k) ∂runLaw M.toSamplerData n) ≤ B
  supMoments : ∀ j : ℕ, 0 < j → Tendsto
    (fun n => ∫ ω, pathSup H (W n ω) ^ j ∂runLaw M.toSamplerData n) atTop
    (𝓝 (∫ w, pathSup H (pathValue w) ^ j ∂ν.toMeasure))
  mixed : ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → Coord m l),
    (∀ n, Integrable (fun ω => coordinateProduct t c (W n ω)) (runLaw M.toSamplerData n)) ∧
    Integrable (fun w => coordinateProduct t c (pathValue w)) ν.toMeasure ∧
    Tendsto (fun n => ∫ ω, coordinateProduct t c (W n ω) ∂runLaw M.toSamplerData n) atTop
      (𝓝 (∫ w, coordinateProduct t c (pathValue w) ∂ν.toMeasure))
  uniformMean : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H,
    ∀ c, |∫ ω, W n ω t c ∂runLaw M.toSamplerData n| < ε
  uniformCov : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H,
    ∀ i j, |covEntry (runLaw M.toSamplerData n) (W n) s i t j - refreshLimitCov M S.moves F s i t j| < ε

/-- The last two displays of the moments paragraph, on the original data scale. -/
structure ObservationMoments (F : RefreshTests M S.moves m l) (H : ℝ) : Prop where
  bias : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ c,
    Real.sqrt (population n) *
      |(∫ ω, S.observation F n ω t c ∂runLaw M.toSamplerData n) - S.centre F t c| < ε
  covariance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covEntry (runLaw M.toSamplerData n) (S.observation F n) s i t j -
      refreshLimitCov M S.moves F s i t j| < ε

def correctedCut (F : RefreshTests M S.moves m l) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (i : Fin l) : ℝ :=
  let Y := S.fluctuation F n ω t
  if t = 0 then Y (.cut i)
  else Y (.cut i) - tau M (r t) (F.base i) * Y (.cut F.oneIndex)

def clockError (F : RefreshTests M S.moves m l) (h : CutoffKind)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  let Y := S.fluctuation F n ω t
  Y (clockCoord h) + Y (massCoord h) / r t

structure CompanionEstimates (F : RefreshTests M S.moves m l) (H : ℝ) : Prop where
  live : ∀ i, VanishesInL2 M H (fun n ω t =>
    S.fluctuation F n ω t (.live i) - S.correctedCut F n ω t i)
  mass : ∀ h, VanishesInL2 M H (fun n ω t =>
    let Y := S.fluctuation F n ω t
    Y (massCoord h) + r t * Y (.cut F.oneIndex))
  clock : ∀ h, VanishesInL2 M H (fun n ω t =>
    let Y := S.fluctuation F n ω t
    Y (clockCoord h) - Y (.cut F.oneIndex))
  taylor : ∀ h (k : ℕ), 0 < k →
    (∀ n, Integrable (fun ω => supError H (S.clockError F h n) ω ^ (2*k)) (runLaw M.toSamplerData n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      errorNorm (runLaw M.toSamplerData n) H (2*k) (S.clockError F h n) ≤ C / Real.sqrt (population n)

/-- At positive tolerance the uncapped index is finite on every noise stream. -/
def stoppedTotal {δ : ℝ} (_hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  S.total n ω (S.stopIndex n ω δ)

def StoppedEvidenceCLT (F : RefreshTests M S.moves m l) (H : ℝ) : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ), ∃ tδ : ℝ, 0 < tδ ∧ remainderCentre M tδ = δ * deadCentre M tδ ∧
    (∀ s : ℝ, 0 < s → remainderCentre M s = δ * deadCentre M s → s = tδ) ∧
    (∀ n, AEMeasurable (fun ω => S.stopIndex n ω δ) (runLaw M.toSamplerData n)) ∧
    (∀ n ω, S.stopExists n ω δ) ∧
    (tδ < H →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(S.stopIndex n ω δ : ℝ) / population n - tδ|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) * (S.stoppedTotal hδ n ω - M.evidence))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 (refreshLimitCov M S.moves F tδ .evidence tδ .evidence).toNNReal))

/-- The full conclusion on a fixed nonnegative horizon. -/
abbrev JointCLTConclusion (F : RefreshTests M S.moves m l) (H : ℝ) : Prop :=
    S.PositiveCutoffs ∧ massRegular M ∧ refreshBackwardRegular M S.moves H ∧ refreshCovarianceRegular M S.moves F H ∧
    (∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)),
      S.GaussianPathLaw F H ν ∧
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure (S.fluctuation F) pathValue ∧
      UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
        (fun n ω => polygon H (n+2) (S.fluctuation F n ω)) pathValue ∧
      S.PathMoments F H (S.fluctuation F) ν ∧
      S.PathMoments F H (fun n ω => polygon H (n+2) (S.fluctuation F n ω)) ν ∧
      J1Weak H (runLaw M.toSamplerData) ν.toMeasure (S.withEvidence F) (S.withEvidenceLimit F)) ∧
    S.ObservationMoments F H ∧ S.CompanionEstimates F H ∧ S.StoppedEvidenceCLT F H

end NestedSampling.RefreshSchedule
