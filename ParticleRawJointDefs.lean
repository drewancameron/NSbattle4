module

public import ParticleAdaptiveObservations
public import ParticleAdaptiveRawCovariance

/-! # Joint observations on adaptive Gaussian rows

All projections use the raw time-dependent oracle in both slots.
The two physical algorithms are compared with a single law on continuous paths.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ParticleReview
section Kernel
variable {d m l : ℕ} (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ)

/-- Apply both coordinate projections to the common raw oracle covariance.
Two evidence coordinates include the double time integral. -/
def rawJointCov (t : ℝ) (c : Coord m l) (v : ℝ) (c' : Coord m l) : ℝ :=
  projectField M F (fun u f => projectField M F (rawXiCov M κ u f) v c') t c

/-- The full ordered series uses the raw oracle covariance at each
simplex time, including the surface term of each generator. -/
def RawBackwardRegular : Prop :=
  ∀ (f : Point d → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
    Measurable (rawBackward M κ s t f) ∧
    (∃ B : ℝ, ∀ u ∈ Icc s t, ∀ x, |rawBackward M κ u t f x| ≤ B) ∧
    (∀ (k : ℕ) x, IntegrableOn (fun u =>
      scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x)
      (timeSimplex (k + 1) s t)) ∧
    (∀ x, Summable (fun k : ℕ => ∫ u in timeSimplex k s t,
      scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x)) ∧
    TendstoUniformly (fun N x => ∑ k ∈ Finset.range N, ∫ u in timeSimplex k s t,
      scaleOrderedResponse (fun v => gaussianSchedule M (κ • oracleCov M v)) u f x)
      (rawBackward M κ s t f) atTop

/-- Integrability and covariance signs for all coordinates on the horizon. -/
structure RawCovarianceRegular (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop where
  surface : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ f : Point d → ℝ,
    Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    IntegrableOn (fun x => f x * (M.p x / ‖gradient M.mass x‖)) {x | M.mass x = a}
      (Measure.euclideanHausdorffMeasure (d - 1))
  surface_unit : ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1
  birth : ∀ t ∈ Icc (0 : ℝ) H, ∀ v ∈ Icc (0 : ℝ) H,
    ∀ f g : Point d → ℝ, Measurable f → Measurable g →
    (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    IntegrableOn (fun s => testCov (fluidLiveMean M s)
      (rawBackward M κ s t f) (rawBackward M κ s v g)) (Ioo 0 (min t v))
  xi_positive_semidefinite : ∀ (k : ℕ) (t : Fin k → Icc (0 : ℝ) H)
      (f : Fin k → Point d → ℝ) (a : Fin k → ℝ),
    (∀ i, Measurable (f i)) → (∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) →
    0 ≤ ∑ i, ∑ j, a i * a j * rawXiCov M κ (t i) (f i) (t j) (f j)
  inner_evidence : ∀ t ∈ Icc (0 : ℝ) H, ∀ v ∈ Icc (0 : ℝ) H,
    ∀ f : Point d → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    IntegrableOn (evidenceIntegrand M (rawXiCov M κ t f)) (Ioo 0 v)
  outer_evidence : ∀ t ∈ Icc (0 : ℝ) H, ∀ v ∈ Icc (0 : ℝ) H,
    ∀ c : Coord m l, IntegrableOn (evidenceIntegrand M
      (fun u f => projectField M F (rawXiCov M κ u f) v c)) (Ioo 0 t)
  variance_nonneg : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, 0 ≤ rawJointCov M κ F t c t c

/-- The joint Gaussian law includes every finite linear combination of
coordinates at arbitrary times, including singular combinations. -/
def RawGaussianLaw (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop :=
  (∀ s t : ClockInterval H, ∀ i j,
    covEntry ν.toMeasure pathValue s i t j = rawJointCov M κ F s i t j) ∧
  ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → Coord m l) (a : Fin k → ℝ),
    let q := ∑ i, ∑ j, a i * a j * rawJointCov M κ F (t i) (c i) (t j) (c j)
    0 ≤ q ∧ ν.toMeasure.map (fun w => ∑ i, a i * w (t i) (c i)) =
      gaussianReal 0 q.toNNReal

end Kernel

open AdaptiveRule
variable {d m l : ℕ}

structure RawJointPathMoments (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ)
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
    ∀ i j, |covEntry (runLaw M.toSamplerData n) (W n) s i t j - rawJointCov M κ F s i t j| < ε

/-- The last two displays of the moments paragraph, on the original data scale. -/
structure RawObservationLimits {M : Model d} (A : AdaptiveRule M) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop where
  bias : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ c,
    Real.sqrt (population n) *
      |(∫ ω, observe A F n ω t c ∂runLaw M.toSamplerData n) - centre M F t c| < ε
  covariance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covEntry (runLaw M.toSamplerData n) (observe A F n) s i t j -
      rawJointCov M κ F s i t j| < ε

/-- Finite-population boundary correction for the i-th live test. -/
def AdaptiveRule.corrected {M : Model d} (A : AdaptiveRule M) (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (i : Fin l) : ℝ :=
  let Y := scaled A F n ω t
  if t = 0 then Y (.cut i)
  else Y (.cut i) - tau M (r t) (F.base i) * Y (.cut F.oneIndex)

structure RawCompanions {M : Model d} (A : AdaptiveRule M) (F : Tests M m l) (H : ℝ) : Prop where
  live : ∀ i, VanishesInL2 M H (fun n ω t =>
    scaled A F n ω t (.live i) - AdaptiveRule.corrected A F n ω t i)
  mass : ∀ h, VanishesInL2 M H (fun n ω t =>
    let Y := scaled A F n ω t
    Y (massCoord h) + r t * Y (.cut F.oneIndex))
  clock : ∀ h, VanishesInL2 M H (fun n ω t =>
    let Y := scaled A F n ω t
    Y (clockCoord h) - Y (.cut F.oneIndex))
  taylor : ∀ h (k : ℕ), 0 < k →
    (∀ n, Integrable (fun ω => supError H (A.logTaylorError h n) ω ^ (2*k)) (runLaw M.toSamplerData n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      errorNorm (runLaw M.toSamplerData n) H (2*k) (A.logTaylorError h n) ≤ C / Real.sqrt (population n)

/-- Existence on every stream and consistency and the stopped evidence CLT
when the exact fluid crossing lies strictly before H. -/
def RawStopped {M : Model d} (A : AdaptiveRule M) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ tδ : ℝ, 0 < tδ ∧ remainderCentre M tδ = δ * deadCentre M tδ ∧
    (∀ s : ℝ, 0 < s → remainderCentre M s = δ * deadCentre M s → s = tδ) ∧
    (∀ n, AEMeasurable (fun ω => hitIndex A n ω δ) (runLaw M.toSamplerData n)) ∧
    (∀ n ω, hitExists A n ω δ) ∧
    (tδ < H →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(hitIndex A n ω δ : ℝ) / population n - tδ|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (totalAtIndex A n ω (hitIndex A n ω δ) - M.evidence))
        atTop id (runLaw M.toSamplerData)
          (gaussianReal 0 (rawJointCov M κ F tδ .evidence tδ .evidence).toNNReal))

end ParticleReview
