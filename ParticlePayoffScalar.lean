module

public import ParticlePayoffLaw
public import RefreshConclusion
import all InitialPathCLT

/-! # T2. Scalar limits at the mean-live stop

The payoff defines the strict comparison while the observable in the total
is allowed to be a different bounded signed mark. Specializing both to the
model likelihood gives the sampler's actual reported evidence.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {δ t : ℝ} {f : Point d → ℝ} {C : ℝ}

/-- The scalar covariance in T1 evaluated at the deterministic crossing. -/
def scheduledTotalVariance (S : RefreshSchedule M) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  generalDrivingCov M t (totalCurve S t f 0) (totalCurve S t f)
    t (totalCurve S t f 0) (totalCurve S t f)

/-- Uncapped completed signed total. The variance limit concerns the actual
variance on the original scale, including when the Gaussian is degenerate. -/
theorem PositivePayoff.clt (g : PositivePayoff d) (S : RefreshSchedule M)
    (hrev : S.Reversible) (hδ : 0 < δ) (ht : 0 < t) (heq : g.gapCentre M δ t = 0)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    0 ≤ scheduledTotalVariance S t f ∧
    TendstoInDistribution (g.scaled S hδ f) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (scheduledTotalVariance S t f).toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, g.observed S hδ f n ω ∂runLaw M.toSamplerData n) - ∫ x, f x ∂M.prior))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (g.observed S hδ f n) (runLaw M.toSamplerData n))
      atTop (𝓝 (scheduledTotalVariance S t f)) := by
  let F : Fin 1 → StoppedReport M t :=
    fun _ => .stopped g hδ ⟨t,ht.le,le_rfl⟩ ht heq f hf ⟨C,bf⟩
  obtain ⟨hp,hd,_,hs⟩ := jointStoppedCLT S hrev ht.le F
  let K := reportCov S (fun i => (F i).comparison)
  have he : 0 ≤ K 0 0 ∧ (multivariateGaussian 0 K).map (fun z => z 0) =
      gaussianReal 0 (K 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  have hv := hd.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  refine ⟨he.1,⟨hv.forall_aemeasurable,aemeasurable_id,?_⟩,hs.bias 0,?_⟩
  · convert! hv.tendsto using 2
    have hmap : (multivariateGaussian 0 K).map
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ∘ id) =
        gaussianReal 0 (scheduledTotalVariance S t f).toNNReal := he.2
    unfold K at hmap
    simp only [Measure.map_id,hmap]
  · refine (hs.covariance 0 0).congr fun n => ?_
    exact congrArg (population n * ·) (covariance_self (g.measurable_observed S hδ hf n).aemeasurable)

variable (S : RefreshSchedule M)

theorem likelihood_gap_eq (M : Model d) (δ t : ℝ) :
    (PositivePayoff.likelihood M).gapCentre M δ t = 0 ↔
      remainderCentre M t = δ * deadCentre M t := by
  have hr : (PositivePayoff.likelihood M).remainder M t = remainderCentre M t := by
    rw [PositivePayoff.remainder_eq]
    exact (integral_indicator (M.measurable_mass measurableSet_Iio)).symm
  rw [PositivePayoff.gapCentre,hr]
  change (1+δ)*remainderCentre M t - δ*M.evidence = 0 ↔ _
  rw [← deadCentre_add_remainderCentre M t]
  constructor <;> intro he <;> linarith

theorem likelihood_observed (hδ : 0 < δ) :
    (PositivePayoff.likelihood M).observed S hδ M.likelihood = S.stoppedTotal hδ := by
  funext n ω
  rw [PositivePayoff.observed,PositivePayoff.likelihood_index]
  rfl

/-- The total in RefreshConclusion with the response covariance written
directly in initial and innovation coordinates. -/
theorem scheduledStoppedEvidence (hrev : S.Reversible) (hδ : 0 < δ) (ht : 0 < t)
    (heq : remainderCentre M t = δ * deadCentre M t) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(S.stopIndex n ω δ : ℝ) / population n - t|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (S.stoppedTotal hδ n ω - M.evidence)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (scheduledTotalVariance S t M.likelihood).toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, S.stoppedTotal hδ n ω ∂runLaw M.toSamplerData n) - M.evidence)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (S.stoppedTotal hδ n) (runLaw M.toSamplerData n))
      atTop (𝓝 (scheduledTotalVariance S t M.likelihood)) := by
  let g := PositivePayoff.likelihood M
  have h0 := (likelihood_gap_eq M δ t).mpr heq
  refine ⟨fun ε hε => ?_,?_⟩
  · simpa only [g,PositivePayoff.likelihood_index] using g.index_lln S hrev hδ ht h0 hε
  · have h := (g.clt S hrev hδ ht h0 g.measurable g.bounded).2
    change TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (g.observed S hδ M.likelihood n ω - M.evidence)) _ _ _ _ ∧
        Tendsto (fun n => Real.sqrt (population n) *
          ((∫ ω, g.observed S hδ M.likelihood n ω ∂runLaw M.toSamplerData n) - M.evidence)) _ _ ∧
        Tendsto (fun n => population n * variance (g.observed S hδ M.likelihood n)
          (runLaw M.toSamplerData n)) _ _ at h
    rw [show g.observed S hδ M.likelihood = S.stoppedTotal hδ from likelihood_observed S hδ] at h
    exact h

end ParticleReview
