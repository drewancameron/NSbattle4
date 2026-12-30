module

public import ParticleAdaptiveRandomEncode
public import ParticleAdaptiveMarkedLaw
public import ParticleAdaptivePayoffMoments
public import ParticleAdaptiveSupportProduct

/-! # Adaptive evidence with structural zeros and score atoms

Encode the conditional prior on the plane and fit the covariance in those
auxiliary coordinates. Each encoded state carries its tie coordinate. The
positive score determines the strict post-replacement hit and the completed
total. An independent pilot of N draws from the original prior estimates
the mass of the positive region. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.RandomRank
open Conull Plateau

variable {d t : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] {L : E → ℝ}

/-- Patch the payoff off the positive region, so the physical stop is
defined on every stream, even outside the event of full probability. -/
def positiveSupportPayoff {μ : Measure E} [IsProbabilityMeasure μ]
    {encode : Point d → E × ℝ} {G : Set (Point d)}
    (h : RandomEncoding M μ (positiveScore L) encode G)
    (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) : PositivePayoff d where
  value := fun x => positiveScore L (encode x).1
  measurable := h.measurable_score.comp h.measurable_state
  pos x := positiveScore_pos L (encode x).1
  bound := (positiveScore_bounded hb).choose
  bounded x := (positiveScore_bounded hb).choose_spec (encode x).1

variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {κ : ℝ}

/-- On the good set the original score is positive, so the patch is
invisible at all live states, births and deletions almost surely. -/
theorem exists_positiveSupportEncoding (hL : Measurable L)
    (hm : 0 < (π {x | 0 < L x}).toReal) (ht : 0 < t) :
    letI : IsProbabilityMeasure (positivePrior π L) := positivePrior_probability π hm
    ∃ (encode : Point 2 → E × ℝ) (G : Set (Point 2)),
      RandomEncoding (witness t ht) (positivePrior π L) (positiveScore L) encode G ∧
      ∀ x ∈ G, 0 < L (encode x).1 := by
  let := positivePrior_probability π hm
  obtain ⟨e,G,h⟩ := exists_randomEncoding (positivePrior π L) (positiveScore_measurable hL) ht
  have hpos : ∀ᵐ y ∂positivePrior π L, 0 < L y :=
    ae_iff.mpr (positivePrior_compl π hL)
  have hs : MeasurePreserving (fun x => (e x).1) (witness t ht).prior (positivePrior π L) :=
    ⟨h.measurable_state,h.map_state⟩
  refine ⟨e,G ∩ {x | 0 < L (e x).1},?_,fun _ hx => hx.2⟩
  refine ⟨h.measurable_score,h.measurable_encode,
    h.measurableSet_good.inter (measurableSet_lt measurable_const (hL.comp h.measurable_state)),
    h.map_prior,?_,
    fun x hx => h.rank_eq x hx.1,fun x hx => h.coordinate_mem x hx.1,
    fun x hx y hy => h.mass_lt_iff x hx.1 y hy.1,
    fun x hx y hy => h.mass_eq_iff x hx.1 y hy.1⟩
  filter_upwards [h.ae_good,hs.quasiMeasurePreserving.ae hpos] with x hx hp
  exact ⟨hx,hp⟩

/-- One conditional encoding works for every fixed positive tolerance.
For each tolerance the crossing and conditional variance are common to
the fitted rule and the oracle. The pilot contributes its Bernoulli
variance to both the limiting law and the actual scaled variance. -/
theorem adaptiveStoppedSupportCLT (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hm : 0 < (π {x | 0 < L x}).toReal)
    (ht : 0 < t) (hκ : 0 < κ) :
    letI : IsProbabilityMeasure (positivePrior π L) := positivePrior_probability π hm
    let M := witness t ht
    ∃ (encode : Point 2 → E × ℝ) (G : Set (Point 2))
      (h : RandomEncoding M (positivePrior π L) (positiveScore L) encode G),
      (∀ x ∈ G, 0 < L (encode x).1) ∧
      ∀ {δ : ℝ} (hδ : 0 < δ),
      let g := positiveSupportPayoff h hb
      let z := ∫ x, positiveScore L x ∂positivePrior π L
      ∃ s : ℝ, 0 < s ∧ g.gapCentre M δ s = 0 ∧
        (∀ u : ℝ, 0 < u → g.gapCentre M δ u = 0 → u = s) ∧
        ∃ w : ℝ, 0 ≤ w ∧ ∀ A : AdaptiveRule M,
          A = rawRule M κ ∨ A = rawOracleRule M κ →
          let K := g.adaptiveIndex A hδ
          let Y := g.adaptiveObserved A hδ g.value
          (∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, (∀ i, A.live n ω k i ∈ G) ∧
            A.birth n ω (k+1) ∈ G ∧ A.deleted n ω (k+1) ∈ G) ∧
          (∀ n, Measurable (K n)) ∧
          (∀ n ω, 1 ≤ K n ω ∧
            g.adaptiveLive A n ω (K n ω) < δ * A.markedDeadSum n ω (K n ω) g.value ∧
            ∀ j, 1 ≤ j → j < K n ω →
              δ * A.markedDeadSum n ω j g.value ≤ g.adaptiveLive A n ω j) ∧
          (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
            {ω | ε ≤ |(K n ω : ℝ) / population n - s|}) atTop (𝓝 0)) ∧
          (∀ n, Measurable (Y n)) ∧
          TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - z))
            atTop id (runLaw M.toSamplerData) (gaussianReal 0 w.toNNReal) ∧
          Tendsto (fun n => Real.sqrt (population n) * ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - z))
            atTop (𝓝 0) ∧
          Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n)) atTop (𝓝 w) ∧
          let α := (π (positiveSet L)).toReal
          let V := z ^ 2 * (α * (1 - α)) + α ^ 2 * w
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
  let := positivePrior_probability π hm
  let M := witness t ht
  obtain ⟨e,G,h,hpos⟩ := exists_positiveSupportEncoding π hL hm ht
  refine ⟨e,G,h,hpos,?_⟩
  intro δ hδ g z
  have he : g.mean M = z := h.integral_comp (positiveScore_measurable hL)
  obtain ⟨s,hs,heq,hu⟩ := g.crossing M hδ
  obtain ⟨w,hw,both⟩ := adaptiveBorelTotalCLT M hκ hs.le g.measurable g.bounded
  refine ⟨s,hs,heq,hu,w,hw,?_⟩
  intro A hA K Y
  have hK := g.measurable_adaptiveIndex A hδ
  have hlln := g.adaptiveIndex_lln hκ hA hδ hs heq
  have hclt := both A hA K hK hlln
  obtain ⟨hbias,hvar⟩ := g.adaptive_bias_variance hκ hA hδ g.measurable g.bounded hw hclt
  rw [← he]
  refine ⟨h.live hκ A hA,hK,?_,hlln,g.measurable_adaptiveObserved A hδ g.measurable,
    hclt,hbias,hvar,adaptiveSupportProduct π hL h0 hb hm A g hδ he hw hclt hbias hvar⟩
  intro n ω
  obtain ⟨h1,hlt⟩ := g.adaptiveIndex_spec A hδ n ω
  exact ⟨h1,hlt,fun _ hj hlt' => g.adaptiveIndex_not_lt A hδ n ω hj hlt'⟩

end ParticleReview.RandomRank
