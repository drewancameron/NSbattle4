module

public import ParticleTimeTrapRisk
public import ParticleLateStopCriterion
public import ParticleShrinkingGaussian

/-! # A Gaussian clock with divergent risk under a rare delay bound

The ordinary crossing law gives a fixed positive probability of a
time within one unit of the exact center. Pair this with the delay
estimate on the very same row for every positive absolute power.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}
  (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd ht

theorem time_trap_typical :
    ∀ᶠ n in atTop, 1/2 ≤ (runLaw M.toSamplerData n).real
      {ω | |firstHitTime M (δ n) n ω - t n| ≤ 1} := by
  have h := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hδ hd
    (fun n => (ht n).1) (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2) one_pos
  simp only [RefreshSchedule.gaussian_stopIndex] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  let A := {ω | |firstHitTime M (δ n) n ω - t n| ≤ 1}
  have hm : MeasurableSet A := measurableSet_le
    (continuous_abs.measurable.comp ((measurable_firstHitTime M (δ n) n).sub_const _))
    measurable_const
  have hu : (runLaw M.toSamplerData n).real Aᶜ ≤ 1/2 := by
    refine (measureReal_mono ?_).trans hn
    intro ω hω
    change ¬ |firstHitTime M (δ n) n ω - t n| ≤ 1 at hω
    exact Or.inl (lt_of_not_ge hω).le
  rw [probReal_compl_eq_one_sub hm] at hu
  change 1/2 ≤ (runLaw M.toSamplerData n).real A
  linarith only [hu]

/-- Weak convergence of the root-population time advance can coexist
with divergent unscaled absolute moments, uniformly over all centers. -/
theorem time_trap_law_of_rare (hdim : (d:ℝ) < 4*M.b)
    (hrare : ∀ᶠ n in atTop, exp (-(population n)^3 * 50) ≤
      (runLaw M.toSamplerData n).real {ω |
        exp ((population n)^4 / 4) ≤ firstHitTime M (δ n) n ω - t n}) :
    TendstoInDistribution (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) ∧
    ∀ q : ℝ, 0 < q → Tendsto (fun n => ⨅ a : ℝ,
      ∫⁻ ω, ENNReal.ofReal (|firstHitTime M (δ n) n ω - a| ^ q) ∂runLaw M.toSamplerData n)
      atTop (𝓝 ⊤) :=
  ⟨shrinking_time_raw M hdim hδ hd ht,fun _ hq =>
    time_trap_risk_uniform (runLaw M.toSamplerData) (fun n => measurable_firstHitTime M (δ n) n)
      (time_trap_typical M hδ hd ht) hrare hq⟩

end ParticleReview.Shrinking
