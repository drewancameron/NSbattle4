module

public import ParticleAdaptivePayoffHit
public import ParticleSupportConditional
public import ParticleSupportMoments
public import ParticleSupportProduct
import ParticleAdaptiveMarkedTime

/-! # Independent positive-mass pilot for an adaptive stopped payoff

The conditional run makes its first strict comparison using completed
events. The pilot uses N independent draws from the original prior and
multiplies the stopped total afterwards, including when all pilot draws
miss the positive region. Only the equality of the conditional means
connects the two state spaces. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.RandomRank
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
  (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- Combine the conditional CLT and actual first two moments with the
independent support pilot. Either Gaussian contribution may be degenerate.
The variance includes the pilot fluctuation at the conditional mean.
The positive-mass hypothesis describes the conditional model. The product
calculation itself uses only the stated identity for its mean. -/
theorem adaptiveSupportProduct (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) (_hm : 0 < (π {x | 0 < L x}).toReal)
    (A : AdaptiveRule M) (g : PositivePayoff d) {δ : ℝ} (hδ : 0 < δ)
    (heq : g.mean M = ∫ x, positiveScore L x ∂positivePrior π L) {v : ℝ} (hv : 0 ≤ v)
    (hclt : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.markedTotal n ω (g.adaptiveIndex A hδ n ω) g.value - g.mean M))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v.toNNReal))
    (hbias : Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, A.markedTotal n ω (g.adaptiveIndex A hδ n ω) g.value ∂runLaw M.toSamplerData n) -
        g.mean M)) atTop (𝓝 0))
    (hvar : Tendsto (fun n => population n *
      variance (fun ω => A.markedTotal n ω (g.adaptiveIndex A hδ n ω) g.value)
        (runLaw M.toSamplerData n)) atTop (𝓝 v)) :
    let Y := fun n ω => A.markedTotal n ω (g.adaptiveIndex A hδ n ω) g.value
    let α := (π (positiveSet L)).toReal
    let V := (g.mean M) ^ 2 * (α * (1 - α)) + α ^ 2 * v
    let R := fun n => (Measure.infinitePi fun _ : ℕ => π).prod (runLaw M.toSamplerData n)
    let Z := fun n (p : (ℕ → E) × Noise M.toSamplerData n) =>
      supportPilot (positiveSet L) n p.1 * Y n p.2
    0 ≤ V ∧
    (∀ n, Measurable (Z n)) ∧
    TendstoInDistribution (fun n p => Real.sqrt (population n) * (Z n p - ∫ x, L x ∂π))
      atTop id R (gaussianReal 0 V.toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) * ((∫ p, Z n p ∂R n) - ∫ x, L x ∂π))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Z n) (R n)) atTop (𝓝 V) := by
  intro Y α V R Z
  have hA := measurableSet_positiveSet hL
  have ha : 0 ≤ α * (1 - α) := by
    rw [show α = (π (positiveSet L)).toReal from rfl, ← variance_supportIndicator π hA]
    exact variance_nonneg _ _
  have hY : ∀ n, Measurable (Y n) :=
    A.measurable_markedTotal_index g.measurable (g.adaptiveIndex A hδ) (g.measurable_adaptiveIndex A hδ)
  have h₂ (n) : MemLp (Y n) 2 (runLaw M.toSamplerData n) := by
    apply MemLp.of_bound (hY n).aestronglyMeasurable g.bound
    exact ae_of_all _ fun ω => A.abs_markedTotal_le n ω _ g.bounded
  rw [supportEvidence_eq_of_bounded π hL h0 hb, ← heq]
  exact ⟨add_nonneg (mul_nonneg (sq_nonneg _) ha) (mul_nonneg (sq_nonneg _) hv),
    fun n => ((measurable_supportPilot hA n).comp measurable_fst).mul ((hY n).comp measurable_snd),
    supportProductCLT _ (runLaw M.toSamplerData) (measurable_supportPilot hA) hY ha hv
      (supportPilotCLT π hA) hclt,
    supportProductMoments π hA (runLaw M.toSamplerData) hY h₂ hbias hvar⟩

end ParticleReview.RandomRank
