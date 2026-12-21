-- From the project root, run lake env lean research/particle-landscape/CheckExtensions.lean
import ParticleExtensions

open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix.Norms.Elementwise
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H b : ℝ}

example : HitComparison S := hitComparison S
example : TotalComparison S := totalComparison S
example (hrev : S.Reversible) : MarkedGramLLN S := markedGramLLN S hrev
example : S.Reversible → FamilyGramLLN S := familyGramLLN S
example : ClockFitConsistency S := clockFitConsistency S

-- Both time arguments range over [0,H], with repeated or empty mark lists.
example {m : ℕ} (hrev : S.Reversible) (hH : 0 ≤ H) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    GenealogicalCovariance S H F :=
  genealogicalCovariance S hrev hH F hf bf

example (hrev : S.Reversible) :
    GenealogicalCovariance S 0 (fun i : Fin 0 => Fin.elim0 i) :=
  genealogicalCovariance S hrev le_rfl _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

-- Fit all four reports at one level. This estimates both the Gaussian
-- covariance and N times the covariance of the actual capped reports.
example (hrev : S.Reversible) (hb : b ∈ Ico 0 H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let Q := Report.threshold b hb f hf bf
    RowL2 M (fun n ω => ‖fittedThresholdCov S Q n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖fittedThresholdCov S Q n ω - population n • actualReportCov S Q n‖) := by
  intro Q
  exact fittedThresholdCov_matrix S hrev Q (fun i => ⟨i,rfl⟩)

-- A fitted conditional-mean block is positive semidefinite on every run.
example {p : ℕ} (Q : Fin p → Report d H) (hq : ∀ i, (Q i).kind = .threshold 2)
    (n : ℕ) (ω : Noise M.toSamplerData n) : (fittedThresholdCov S Q n ω).PosSemidef :=
  fittedThresholdCov_means_posSemidef S Q hq n ω

-- Only this contrast needs positive limiting variance.
example {p : ℕ} (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hq : ∀ i, ∃ j, (Q i).kind = .threshold j)
    (a : Fin p → ℝ) (ha : 0 < posteriorContrastVariance a (reportCov S Q)) :
    TendstoInDistribution (reportPivot S Q a (fittedThresholdCov S Q)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  fittedThresholdPivot_standardNormal S hrev hH Q hq a ha

-- At one external level, mix all four rows, a total, a record and a repeat.
-- The endpoint H is allowed for both the record and the completed total.
example (hrev : S.Reversible) (hb : b ∈ Ico 0 H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (bg : ∃ D : ℝ, ∀ x, |g x| ≤ D) :
    let t : ClockInterval H := ⟨H, hb.1.trans hb.2.le, le_rfl⟩
    let q := Report.threshold b hb f hf bf
    let Q : Fin 7 → Report d H := ![q 0, q 1, q 2, q 3, Report.total t g hg bg,
      Report.record t f hf bf, q 1]
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) := by
  intro t q Q
  exact (jointCLT S hrev (hb.1.trans hb.2.le) Q).2.1

#check ParticleReview.jointCLT
#check ParticleReview.simultaneous_failure_bound
#check ParticleReview.reportCov_bilinear
#check ParticleReview.reportCov_time_time
#check ParticleReview.hitTime_covariance_split
#check ParticleReview.survival_covariance
#check ParticleReview.totalAt_gaussian
#check ParticleReview.clock_covariance_split
#check ParticleReview.family_target_split
#check ParticleReview.family_target_raw
#check ParticleReview.condExp_seedFamilySize_pow_le
#check ParticleReview.condDistrib_seedBirth
#check ParticleReview.familyGram_modulus
#check ParticleReview.summed_refresh_change
#check ParticleReview.familyGramLLN
#check ParticleReview.clockFitConsistency
#check ParticleReview.genealogicalCovariance
#check ParticleReview.genealogicalInference
#check ParticleReview.fittedThresholdContrast_ratio
#check ParticleReview.reportPivot_nonpositive
#check ParticleReview.fittedThresholdCov_fromLog
#check ParticleReview.hitSuccess_likelihood
#check ParticleReview.likelihoodCovFit_matrix
#print axioms ParticleReview.jointCLT
#print axioms ParticleReview.marked_covariance_split
#print axioms ParticleReview.clockFitConsistency
#print axioms ParticleReview.genealogicalCovariance
#print axioms ParticleReview.genealogicalInference

-- G3 uses the same seed forest for both kinds, including repeated and zero times.
example {m : ℕ} (hrev : S.Reversible) (hH : 0 ≤ H)
    (I : Fin m → G3Kind) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) :
    JointGenealogicalCovariance S H I F :=
  jointGenealogicalCovariance S hrev hH I F hf bf

example (hrev : S.Reversible) :
    JointGenealogicalCovariance S 0 (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) :=
  jointGenealogicalCovariance S hrev le_rfl _ _ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

example (hrev : S.Reversible) (hH : 0 ≤ H) (f g : Point d → ℝ)
    (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g) :
    UniformPairL2 M H (fun n ω t u =>
      (∑ a, cutScore S n (completed n t) a ω f * totalScore S n (completed n u) a ω g) /
        population n - g3Target S .cut f .total g t u) :=
  g3Covariance_pair S hrev hH .cut .total hf.meas hg.meas hf.bound.choose_spec hg.bound.choose_spec

-- All four capped reports, a signed total at H, and a repeated probability.
example (hrev : S.Reversible) (hb : b ∈ Ico 0 H)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (bg : ∃ D : ℝ, ∀ x, |g x| ≤ D) :
    let t : ClockInterval H := ⟨H, hb.1.trans hb.2.le, le_rfl⟩
    let q := Report.threshold b hb f hf bf
    let Q : Fin 6 → Report d H := ![q 0, q 1, q 2, q 3, Report.total t g hg bg, q 1]
    (∀ n ω, (g3ReportCov S Q n ω).PosSemidef) ∧
    RowL2 M (fun n ω => ‖g3ReportCov S Q n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖g3ReportCov S Q n ω - population n • actualReportCov S Q n‖) := by
  intro t q Q
  refine ⟨g3ReportCov_posSemidef S Q,g3ReportCov_matrix S hrev Q ?_⟩
  intro i
  fin_cases i <;> simp [Q,q,Report.threshold,Report.total]

example {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      g3EvidenceSE M n (stopIndex M.toSamplerData n ω δ) ω) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  g3ReportedEvidence_standardNormal M hδ

open scoped BoundedContinuousFunction in
example {p : ℕ} {δ : ℝ} (hδ : 0 < δ) (F : Fin p → Point d →ᵇ ℝ) (a : Fin p → ℝ)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * F i x) =ᵐ[M.prior] fun _ => c) :
    TendstoInDistribution (fun n ω => g3PosteriorPivot M F a n ω (stopIndex M.toSamplerData n ω δ))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  g3ReportedPosterior_nonconstant_standardNormal M F hδ a hn

#check ParticleReview.familyTotal_one_seed
#check ParticleReview.totalScore_const
#check ParticleReview.g3Gram_zero
#check ParticleReview.g3Covariance_matrix
#check ParticleReview.markedGenealogicalCovariance
#check ParticleReview.g3StoppedCov_matrix
#check ParticleReview.g3ReportedEvidenceVariance_ratio
#check ParticleReview.g3ReportedPosteriorCov_norm_consistent
#print axioms ParticleReview.jointGenealogicalCovariance
#print axioms ParticleReview.jointGenealogicalInference
#print axioms ParticleReview.g3ReportedEvidence_standardNormal
#print axioms ParticleReview.g3ReportedPosterior_nonconstant_standardNormal

-- The log calculation itself uses no model, transition kernel or true level mass.
example {p n : ℕ} (rows : Fin p → G3LogRow n) : (g3CovFromLog rows).PosSemidef :=
  g3CovFromLog_posSemidef rows

#check ParticleReview.g3ReportCov_fromLog

-- Fix the terminal time and take the supremum over reset times before integration.
example (hrev : S.Reversible) {t C D : ℝ} (ht : 0 ≤ t)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    UniformRowL2 M t (fun n ω l => splitPairs S n ω l t f g - splitIntegral S l t f g) :=
  splitTimeGenealogy S hrev ht hf hg bf bg

example (hrev : S.Reversible) {t : ℝ} (ht : 0 < t) :
    UniformRowL2 M t (fun n ω l => splitProfile S n ω l t - splitProfileLimit S l t) :=
  splitProfile_uniform S hrev ht

#check ParticleReview.differentCov_hit
#check ParticleReview.differentCov_gaussian
#check ParticleReview.familyMeanSubstitution_rate
#check ParticleReview.g3FounderConcentration_rate
#check ParticleReview.SeedAudit.mixture_ever_cross
#check ParticleReview.occupancy_empty_bound
#print axioms ParticleReview.splitTimeGenealogy_integral
#print axioms ParticleReview.differentCov_gaussian
#print axioms ParticleReview.SeedAudit.mixture_ever_cross
#check ParticleReview.splitProfileLimit_survival

-- E2. The initial cloud supplies D(0) in addition to the birth integral.
open scoped Topology in
example {x : Point d} (hx : M.V x = 0) :
    Tendsto (fun b => r b * xiCov M b (cutTest M (r b) (fun _ => 1))
      b (cutTest M (r b) (fun _ => 1))) atTop
      (𝓝 (rareDecay M x 0 + ∫ s in Ioi (0:ℝ), r s * rareDecay M x s)) ∧
    rareCoefficient M x ∈ Ioo 0 2 :=
  ⟨rareThreshold_limit M hx,rareCoefficient_mem_Ioo M x⟩

-- Each inner limit is over the physical rows at fixed b with fixed cap b+1.
open scoped Topology in
example {x : Point d} (hx : M.V x = 0) :
    Tendsto (fun b => r b * limUnder atTop (fun n => population n *
      covariance (survival (.gaussian M) (b+1) b n) (survival (.gaussian M) (b+1) b n)
        (runLaw M.toSamplerData n) / (r b)^2)) atTop (𝓝 (rareCoefficient M x)) :=
  rareSurvival_iterated M hx (fun b => b+1) (fun b _ => lt_add_one b)

#check ParticleReview.rareClock_iterated
#check ParticleReview.rareHit_iterated
#print axioms ParticleReview.rareThreshold_limit
#print axioms ParticleReview.rareClock_iterated
#print axioms ParticleReview.rareSurvival_iterated
#print axioms ParticleReview.mirrorDensity_integral
#print axioms ParticleReview.mirrorRight_derivative_gap

-- T = n+1 below. Each inner level limit holds T fixed.
open scoped Topology in
example {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n => liminf (scaleRatio M σ n) atTop) atTop (𝓝 1) ∧
    Tendsto (fun n => limsup (scaleRatio M σ n) atTop) atTop (𝓝 1) :=
  scaledGaussian_ideal M hσ

example : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ σ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
    ∀ᶠ b : ℝ in atTop, C * Real.exp (γ*b) ≤ scaledGaussianVariance M σ b :=
  scaledGaussian_large M

-- On a physical row n, the population is n+2. The fit omits one label.
example (c C κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    {n : ℕ} (k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (clippedMatrix M c C κ k X o).PosDef :=
  clippedMatrix_posDef M c C κ hc hcC k X o

example (σ κ : ℝ) :
    clippedRule M (σ^2) (σ^2) κ = oracleRule M (σ^2) (σ^2) κ :=
  clippedRule_eq_oracle M κ σ

#check ParticleReview.scaledGaussian_eventually
#check ParticleReview.clippedBirth_law
#check ParticleReview.clippedBirth_predict
#print axioms ParticleReview.scaledGaussian_ideal
#print axioms ParticleReview.scaledGaussian_large
#print axioms ParticleReview.clippedBirth_law
#print axioms ParticleReview.clippedBirth_fluid_error
