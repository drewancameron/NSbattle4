module

public import ParticleBatchInnovation
public import ParticleBatchRecords
public import Mathlib.Probability.Moments.Variance

/-! # Initialization and paired birth noise

G2T.19 and the variance proxy for G3.12 on the product row. The bracket
conditions on the history including the fresh order. Paired covariance
has a factor two before division by the population. Initialization enters
once. ParticleBatchBracketLimit proves the analogue of G2T.20.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def birthPredictableCov (n k : ℕ) (f g : Point d → ℝ) (ω : Noise M n) : ℝ :=
  let X := live S n ω k
  let o := (ω.2 k).1
  2 * (prediction S X o (f*g) - prediction S X o f * prediction S X o g)

def sourceNumerator (n : ℕ) (f : Point d → ℝ) (k : ℕ) (ω : Noise M n) : ℝ :=
  (∑ i : Label (n+1), (f (ω.1 i) - ∫ z, f z ∂M.prior)) +
    ∑ j ∈ Finset.range k, innovation S n j f ω

def sourceVarianceProxy (n J : ℕ) (g : Point d → ℝ) (ω : Noise M n) : ℝ :=
  variance g M.prior + (∑ j ∈ Finset.range J, birthPredictableCov S n j g g ω) / population (n+1)

theorem measurable_sourceNumerator (n : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (k : ℕ) : Measurable (sourceNumerator S n f k) :=
  (Finset.measurable_fun_sum _ fun i _ => (hf.comp ((measurable_pi_apply i).comp
    measurable_fst)).sub measurable_const).add (Finset.measurable_fun_sum _ fun i _ =>
      measurable_innovation S n i ⟨hf, B, hb⟩)

theorem condExp_innovation_cov (n k : ℕ) {f g : Point d → ℝ} (hf : BB f) (hg : BB g) :
    (runLaw M n)[innovation S n k f * innovation S n k g |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n]
      birthPredictableCov S n k f g :=
  condExp_innovation_mul S n k hf hg

end ParticleReview.Batch
