import ParticleExtensions

/-! # Independent acceptance test for the adaptive joint CLT

The target restates the conclusions separately using the adaptive sampler primitives.
The final proof checks every field through the public ParticleExtensions import.
Compare model/Challenge.lean and Solution.lean. See adaptive-joint.md for the proof.
Run lake env lean research/particle-landscape/AdaptiveJointTargets.lean.
-/

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ParticleReview.AdaptiveTarget

section Observations
variable {d m l : ℕ} {M : Model d} (A : AdaptiveRule M) (F : Tests M m l) (H : ℝ)

/-- Weight each deletion by the exact difference of consecutive remaining weights. -/
def dead (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * M.likelihood (A.deleted n ω (i+1))

/-- Use the live labels after replacement, counting every copy. -/
def remainder (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  remainingWeight n k * A.liveMean n ω k M.likelihood

def totalAtIndex (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  dead A n ω k + remainder A n ω k

def hitExists (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ remainder A n ω k < δ * dead A n ω k

/-- First strict post-replacement hit, with zero reserved for an empty hitting set. -/
def hitIndex (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : ℕ := by
  classical
  exact if h : hitExists A n ω δ then Nat.find h else 0

/-- The moving cut acts on the initial particles and every recorded birth. -/
def observe (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : Coord m l → ℝ
  | .record i => A.recordAt n ω t (F.record i)
  | .cut i => A.recordAt n ω t (cutTest M (r t) (F.base i))
  | .current => A.currentMass n ω (completed n t)
  | .revealed => A.revealedMass n ω (completed n t)
  | .currentClock => -Real.log (A.currentMass n ω (completed n t))
  | .revealedClock => -Real.log (A.revealedMass n ω (completed n t))
  | .live i => A.liveMean n ω (completed n t) (F.base i)
  | .evidence => totalAtIndex A n ω (completed n t)

def scaled (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (c : Coord m l) : ℝ :=
  Real.sqrt (population n) * (observe A F n ω t c - centre M F t c)

/-- Append the three evidence coordinates from the same adaptive run. -/
def extended (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : Coord m l ⊕ EvidencePart → ℝ
  | .inl c => scaled A F n ω t c
  | .inr .dead => Real.sqrt (population n) * (dead A n ω (completed n t) - deadCentre M t)
  | .inr .remainder => Real.sqrt (population n) *
      (remainder A n ω (completed n t) - remainderCentre M t)
  | .inr .total => scaled A F n ω t .evidence

/-- First finite-row target. The empirical record here has no fractional birth. -/
def CutBound : Prop :=
  ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ)
    (f : Point d → ℝ) (B : ℝ), (∀ x, |f x| ≤ B) →
    |A.liveMean n ω k f - A.recordMean n ω k (cutTest M a f)| ≤
      B * |1 - A.recordMean n ω k (cutTest M a (fun _ => 1))|

/-- The first path target keeps the actual post-replacement likelihood mean. -/
def LikelihoodCompanion : Prop :=
  VanishesInL2 M H (fun n ω t =>
    Real.sqrt (population n) *
      (A.liveMean n ω (completed n t) M.likelihood - fluidLiveMean M t M.likelihood) -
    (A.centeredRecord n ω t (cutTest M (r t) M.likelihood) -
      M.likelihoodMass (r t) * A.unitCutValue n ω t))

/-- The completed evidence projection uses the exact widths, including at the last knot. -/
def EvidenceProjection : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H),
    let V := fun s => Real.sqrt (population n) *
      (A.liveMean n ω (completed n s) M.likelihood - fluidLiveMean M s M.likelihood)
    let X := fun s => A.centeredRecord n ω s M.likelihood
    let g := fun s => r s * (X s - V s)
    IntervalIntegrable g volume 0 t ∧
    |Real.sqrt (population n) * (totalAtIndex A n ω (completed n t) - M.evidence) -
      (r t * X t + ∫ s in (0:ℝ)..(t:ℝ), g s)| ≤ C / Real.sqrt (population n)

end Observations

section Kernel
variable {d m l : ℕ} (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ)

/-- Apply both coordinate projections to the common raw oracle covariance.
Two evidence coordinates include the double time integral. -/
def jointCov (t : ℝ) (c : Coord m l) (v : ℝ) (c' : Coord m l) : ℝ :=
  projectField M F (fun u f => projectField M F (rawXiCov M κ u f) v c') t c

/-- The full ordered series uses the raw oracle covariance at each
simplex time, including the surface term of each generator. -/
def BackwardRegular : Prop :=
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
structure CovarianceRegular (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop where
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
  variance_nonneg : ∀ t ∈ Icc (0 : ℝ) H, ∀ c, 0 ≤ jointCov M κ F t c t c

/-- The joint Gaussian law includes every finite linear combination of
coordinates at arbitrary times, including singular combinations. -/
def GaussianLaw (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop :=
  (∀ s t : ClockInterval H, ∀ i j,
    covEntry ν.toMeasure pathValue s i t j = jointCov M κ F s i t j) ∧
  ∀ (k : ℕ) (t : Fin k → ClockInterval H) (c : Fin k → Coord m l) (a : Fin k → ℝ),
    let q := ∑ i, ∑ j, a i * a j * jointCov M κ F (t i) (c i) (t j) (c j)
    0 ≤ q ∧ ν.toMeasure.map (fun w => ∑ i, a i * w (t i) (c i)) =
      gaussianReal 0 q.toNNReal

end Kernel

variable {d m l : ℕ}

structure JointPathMoments (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ)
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
    ∀ i j, |covEntry (runLaw M.toSamplerData n) (W n) s i t j - jointCov M κ F s i t j| < ε

/-- The last two displays of the moments paragraph, on the original data scale. -/
structure ObservationLimits {M : Model d} (A : AdaptiveRule M) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop where
  bias : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ c,
    Real.sqrt (population n) *
      |(∫ ω, observe A F n ω t c ∂runLaw M.toSamplerData n) - centre M F t c| < ε
  covariance : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
    |population n * covEntry (runLaw M.toSamplerData n) (observe A F n) s i t j -
      jointCov M κ F s i t j| < ε

/-- Finite-population boundary correction for the i-th live test. -/
def corrected {M : Model d} (A : AdaptiveRule M) (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (i : Fin l) : ℝ :=
  let Y := scaled A F n ω t
  if t = 0 then Y (.cut i)
  else Y (.cut i) - tau M (r t) (F.base i) * Y (.cut F.oneIndex)

structure Companions {M : Model d} (A : AdaptiveRule M) (F : Tests M m l) (H : ℝ) : Prop where
  live : ∀ i, VanishesInL2 M H (fun n ω t =>
    scaled A F n ω t (.live i) - corrected A F n ω t i)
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
def Stopped {M : Model d} (A : AdaptiveRule M) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop :=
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
          (gaussianReal 0 (jointCov M κ F tδ .evidence tδ .evidence).toNNReal))

/-- Every path and moment statement for one algorithm uses the same law. -/
structure Conclusions {M : Model d} (A : AdaptiveRule M) (κ : ℝ) (F : Tests M m l) (H : ℝ)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) : Prop where
  positive : A.PositiveCutoffs
  raw : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (scaled A F) pathValue
  polygonal : UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
    (fun n ω => polygon H (n+2) (scaled A F n ω)) pathValue
  rawMoments : JointPathMoments M κ F H (scaled A F) ν
  polygonMoments : JointPathMoments M κ F H (fun n ω => polygon H (n+2) (scaled A F n ω)) ν
  evidence : J1Weak H (runLaw M.toSamplerData) ν.toMeasure (extended A F) (withEvidenceLimit M F)
  observation : ObservationLimits A κ F H
  companions : Companions A F H
  stopped : Stopped A κ F H

/-- One common law is chosen before the empirical rule or its deterministic oracle.
The model, test family, tuning constant and finite horizon are arbitrary. -/
def Goal (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Prop :=
  0 < κ → 0 ≤ H →
    massRegular M ∧ BackwardRegular M κ H ∧ CovarianceRegular M κ F H ∧
    ∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)), GaussianLaw M κ F H ν ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        Conclusions A κ F H ν

section Verification
variable {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

example : CutBound A :=
  fun n ω k a _ _ hb => A.live_record_cut_bound n ω k a hb

example (hκ : 0 < κ) (hH : 0 ≤ H) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) :
    LikelihoodCompanion A H := raw_likelihoodCompanion M hκ hH hA

example : EvidenceProjection A H := A.evidence_projection H

private theorem checkMoments {F : Tests M m l}
    {W : (n : ℕ) → Noise M.toSamplerData n → ℝ → Coord m l → ℝ}
    {ν : ProbabilityMeasure (LimitPaths H (Coord m l))}
    (h : RawJointPathMoments M κ F H W ν) : JointPathMoments M κ F H W ν :=
  ⟨h.finiteRow,h.finiteLimit,h.evenBound,h.supMoments,h.mixed,h.uniformMean,h.uniformCov⟩

/-- Only the packaging of the independent structures changes. The law
and the actual observations in every field are the original witnesses. -/
theorem verified (M : Model d) (κ : ℝ) (F : Tests M m l) (H : ℝ) : Goal M κ F H := by
  intro hκ hH
  obtain ⟨hm,hb,hc,ν,hg,both⟩ := adaptiveGeneralJointCLT M κ F H hκ hH
  refine ⟨hm,hb,⟨hc.surface,hc.surface_unit,hc.birth,hc.xi_positive_semidefinite,
    hc.inner_evidence,hc.outer_evidence,hc.variance_nonneg⟩,ν,hg,fun A hA => ?_⟩
  have h := both A hA
  exact ⟨h.positive,h.raw,h.polygonal,checkMoments h.rawMoments,checkMoments h.polygonMoments,
    h.evidence,⟨h.observation.bias,h.observation.covariance⟩,
    ⟨h.companions.live,h.companions.mass,h.companions.clock,h.companions.taylor⟩,h.stopped⟩

-- Compare the library Taylor error directly with Challenge.clockError
-- written in terms of the two observation coordinates on this row.
example (F : Tests M m l) (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    A.logTaylorError h n ω t =
      scaled A F n ω t (clockCoord h) + scaled A F n ω t (massCoord h) / r t := by
  cases h <;> rfl

#print axioms ParticleReview.adaptiveGeneralJointCLT
#print axioms ParticleReview.AdaptiveTarget.verified

end Verification
end ParticleReview.AdaptiveTarget
