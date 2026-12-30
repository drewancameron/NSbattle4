module

public import ParticleSupportConditional
public import ParticleSupportMoments
public import ParticleSupportProduct
public import ParticleRandomRankStopped
import ParticleTotalModulus

/-! # Stopped evidence in the presence of structural zeros

The run starts from the prior conditioned on positive likelihood. Its
randomized rank, proposals and first strict stop use this conditional model.
A separate sample of the same population size from the original prior
estimates the positive mass. Multiplication takes place after the stop,
including on streams where the pilot found no positive values. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.RandomRank
open Conull

private theorem observed_memLp_two {d : ℕ} {M : Model d} {S : RefreshSchedule M}
    {E : Type*} [MeasurableSpace E] [MeasurableEq E] {P : Presentation S E}
    (g : Payoff P) (hS : S.Reversible) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    MemLp (g.observed δ g.value n) 2 (P.targetLaw n) := by
  apply (g.observed_identDistrib hS hδ g.measurable n).memLp_iff.mp
  obtain ⟨C, hC⟩ := g.bounded
  apply MemLp.of_bound
    (g.lift.measurable_observed S hδ (g.measurable.comp P.measurable_encode) n).aestronglyMeasurable C
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs]
  exact abs_gridTotal S (f := g.value ∘ P.encode) (fun x => hC (P.encode x)) n ω _

variable {t : ℕ} {E : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- The conditional run has a measurable first strict post-replacement
hit on every stream, with a consistent rescaled index. Its exact-width
completed total times the independent pilot estimates the original
evidence. Both the CLT variance and the actual scaled variance include
the Bernoulli pilot contribution. -/
theorem stoppedSupportCLT (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hm : 0 < (π {x | 0 < L x}).toReal)
    (ht : 0 < t) (K : Fin t → Kernel E E) (hK : ∀ i, IsMarkovKernel (K i))
    (hrev : ∀ i, (K i).IsReversible (positivePrior π L)) :
    ∃ (S : RefreshSchedule (Plateau.witness t ht)) (P : Presentation S (E × ℝ)),
      P.Realizes ((positivePrior π L).prod unitDraw)
        (rank (positivePrior π L) (positiveScore L)) (fun i => augment (K i)) ∧ S.Reversible ∧
      ∀ {δ : ℝ}, 0 < δ →
      let g := scorePayoff P (positiveScore_measurable hL) (positiveScore_pos L)
        (positiveScore_bounded hb)
      let z := ∫ x, positiveScore L x ∂positivePrior π L
      let Y := g.observed δ g.value
      ∃ s : ℝ, 0 < s ∧ g.gapCentre δ s = 0 ∧
        (∀ v : ℝ, 0 < v → g.gapCentre δ v = 0 → v = s) ∧
        (∀ n, Measurable (g.index δ n)) ∧
        (∀ n ζ, g.clears δ n ζ (g.index δ n ζ) ∧
          ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k) ∧
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.targetLaw n
          {ζ | ε ≤ |(g.index δ n ζ : ℝ) / population n - s|}) atTop (𝓝 0)) ∧
        let w := P.targetTotalCov (fun i => augment (K i)) s g.value s g.value
        0 ≤ w ∧
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
          atTop id P.targetLaw (gaussianReal 0 w.toNNReal) ∧
        Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
          atTop (𝓝 0) ∧
        Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 w) ∧
        let α := (π (positiveSet L)).toReal
        let V := z ^ 2 * (α * (1 - α)) + α ^ 2 * w
        let R := fun n => (Measure.infinitePi fun _ : ℕ => π).prod (P.targetLaw n)
        let Z := fun n (p : (ℕ → E) × Presentation.TargetNoise (Plateau.witness t ht) (E × ℝ) n) =>
          supportPilot (positiveSet L) n p.1 * Y n p.2
        0 ≤ V ∧
        (∀ n, Measurable (Z n)) ∧
        TendstoInDistribution (fun n p => Real.sqrt (population n) * (Z n p - ∫ x, L x ∂π))
          atTop id R (gaussianReal 0 V.toNNReal) ∧
        Tendsto (fun n => Real.sqrt (population n) * ((∫ p, Z n p ∂R n) - ∫ x, L x ∂π))
          atTop (𝓝 0) ∧
        Tendsto (fun n => population n * variance (Z n) (R n)) atTop (𝓝 V) := by
  have := positivePrior_probability π hm
  obtain ⟨S, P, hP, hS, hstop⟩ := stoppedScoreCLT (positivePrior π L)
    (positiveScore_measurable hL) (positiveScore_pos L) (positiveScore_bounded hb) ht K hK hrev
  refine ⟨S, P, hP, hS, ?_⟩
  intro δ hδ g z Y
  obtain ⟨s, hs, heq, hu, _, hi, hw, hy, hmean, hvar⟩ := hstop hδ
  refine ⟨s, hs, heq, hu, g.measurable_index δ, g.index_first_all hδ, hi, hw, hy, hmean, hvar, ?_⟩
  intro α V R Z
  have hA := measurableSet_positiveSet hL
  have ha : 0 ≤ α * (1 - α) := by
    rw [show α = (π (positiveSet L)).toReal from rfl, ← variance_supportIndicator π hA]
    exact variance_nonneg _ _
  have hY : ∀ n, Measurable (Y n) := g.measurable_observed δ g.measurable
  rw [supportEvidence_eq π hL h0]
  exact ⟨add_nonneg (mul_nonneg (sq_nonneg z) ha) (mul_nonneg (sq_nonneg α) hw),
    fun n => ((measurable_supportPilot hA n).comp measurable_fst).mul ((hY n).comp measurable_snd),
    supportProductCLT _ P.targetLaw (measurable_supportPilot hA) hY ha hw (supportPilotCLT π hA) hy,
    supportProductMoments π hA P.targetLaw hY (observed_memLp_two g hS hδ) hmean hvar⟩

end ParticleReview.RandomRank
