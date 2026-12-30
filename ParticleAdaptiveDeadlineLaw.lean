module

public import ParticleAdaptiveZeroPrior
public import ParticleAdaptiveZeroDeadline

/-! # Finite search with the same limiting laws

A deterministic deadline is useful when the likelihood can vanish. Choose
a fixed physical horizon strictly beyond the crossing. Search through the
completed grid and use the initial total if there has been no strict hit.
For either rule, the two index choices have the same marginal CLTs. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ParticleReview.Conull

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] {π : Measure E}
  [IsProbabilityMeasure π] {L u : E → ℝ} {e : Point d → E × ℝ} {G : Set (Point d)}
  {κ δ H t : ℝ}

/-- The Gaussian variances are chosen before the rule and the index.
Taking u = L gives the evidence law in the first slot. -/
theorem FullPriorStop.deadline (h : RandomEncoding M π L e G)
    (stop : FullPriorStop M π L (fun x => (e x).1) κ δ t)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (hm : 0 < (π {y | 0 < L y}).toReal) (hκ : 0 < κ) (hδ : 0 < δ) (htH : t < H)
    (hu : Measurable u) (bu : ∃ C : ℝ, ∀ y, |u y| ≤ C) :
    let p := fun x => (e x).1
    let f := L ∘ p
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ A : AdaptiveRule M,
      A = rawRule M κ ∨ A = rawOracleRule M κ →
      (∀ q : ℕ, Tendsto (fun n => population n ^ q * (runLaw M.toSamplerData n).real
        {ω | A.zeroDeadline f δ H n ω = 0}) atTop (𝓝 0)) ∧
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ,
        K = A.zeroDeadline f δ H ∨ K = A.zeroIndex f δ →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedTotal n ω (K n ω) (u ∘ p) - ∫ y, u y ∂π))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.zeroPosterior f (u ∘ p) n ω (K n ω) -
          (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 W.toNNReal) := by
  intro p f
  obtain ⟨B,hb⟩ := hb
  obtain ⟨C,bu⟩ := bu
  have hf : Measurable f := h.measurable_score.comp h.measurable_state
  have hz : ∀ x, 0 ≤ f x := fun x => h0 (p x)
  have bf : ∀ x, |f x| ≤ B := fun x => hb (p x)
  have hμ := zeroGap_mean_pos M hf hz bf hm measureReal_le_one (h.positive_iff_mass h0)
  have hc : Measurable (u ∘ p) := hu.comp h.measurable_state
  have bc : ∀ x, |(u ∘ p) x| ≤ C := fun x => bu (p x)
  obtain ⟨V,hV,total⟩ := adaptiveBorelTotalCLT M hκ stop.positive.le hc bc
  obtain ⟨W,hW,post⟩ := adaptiveZeroPosteriorCLT M hκ stop.positive.le hf bf hμ hc bc
  refine ⟨V,W,hV,hW,fun A hA => ⟨A.zeroDeadline_miss_rate hκ hA hf hz bf hδ
    stop.positive stop.crossing stop.before stop.after htH,?_⟩⟩
  intro K hK
  have hmeas : ∀ n, Measurable (K n) := by
    rcases hK with rfl|rfl
    · exact A.measurable_zeroDeadline hf δ H
    · exact A.measurable_zeroIndex hf δ
  have hlim : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0) := by
    rcases hK with rfl|rfl
    · exact A.zeroDeadline_lln hκ hA hf hz bf hδ stop.positive stop.crossing
        stop.before stop.after htH
    · exact stop.consistent A hA
  rw [← h.integral_comp hu,← h.integral_comp (f := fun y => L y * u y)
    (h.measurable_score.mul hu),← h.integral_comp h.measurable_score]
  exact ⟨total A hA K hmeas hlim,post A hA K hmeas hlim⟩

end ParticleReview.Conull
