module

public import ParticleConullStopTrace
public import ParticleRandomRankRunPatch

/-! # Uncapped stops under almost-everywhere implementations

The first strict comparison and the signed totals are measurable functions
of the labelled trajectory. The implementation needs to draw each target
kernel only at prior-almost every seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
open NestedSampling.RankPresentation (Sequence)
namespace ParticleReview.Conull
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : Presentation S E} {π : Measure E} {ρ : E → ℝ}
    {K : Fin M.T → Kernel E E} {D : Fin M.T → E → Point d × ℝ → E} {δ t H : ℝ}

private theorem readout_identDistrib (P : Presentation S E) (n : ℕ)
    {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} {X : Ω → Sequence E n} (hm : Measurable X)
    (he : μ.map X = (P.targetLaw n).map (P.simSequence P.draw n))
    {f : Presentation.TargetNoise M E n → B} {F : Sequence E n → B}
    (hF : Measurable F) (hf : ∀ ζ, F (P.simSequence P.draw n ζ) = f ζ) :
    IdentDistrib f (fun ω => F (X ω)) (P.targetLaw n) μ := by
  have hi : IdentDistrib (P.simSequence P.draw n) X (P.targetLaw n) μ :=
    ⟨(P.measurable_simSequence P.measurable_draw n).aemeasurable, hm.aemeasurable, he.symm⟩
  rw [show f = F ∘ P.simSequence P.draw n from funext fun ζ => (hf ζ).symm]
  exact hi.comp hF

theorem Stopped.trace_identDistrib (Q : Fin a → Stopped P H) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Sequence E n}
    (hm : Measurable X) (he : μ.map X = (P.targetLaw n).map (P.simSequence P.draw n)) :
    IdentDistrib (fun ζ i => (Q i).observed n ζ)
      (fun ω i => (Q i).traceObserved n (X ω)) (P.targetLaw n) μ :=
  readout_identDistrib P n hm he (F := fun s i => (Q i).traceObserved n s)
    (Measurable.of_eval fun i => (Q i).measurable_traceObserved n)
    (fun ζ => funext fun i => (Q i).traceObserved_draw n ζ)

/-- Any simulator with the same trajectory law inherits all mixed moments
and the joint limit for the uncapped and fixed reports. -/
theorem traceJointStopped [MeasurableEq E] (P : Presentation S E)
    (hrev : S.Reversible) (h : P.Realizes π ρ K) (hH : 0 ≤ H)
    (Q : Fin a → Stopped P H)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → Sequence E n} (hm : ∀ n, Measurable (X n))
    (he : ∀ n, (μ n).map (X n) = (P.targetLaw n).map (P.simSequence P.draw n)) :
    JointLimit μ (fun i n ω => (Q i).traceObserved n (X n ω))
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov K (fun i => (Q i).comparison)) :=
  (jointStopped P hrev h hH Q).transfer fun n => Stopped.trace_identDistrib Q n (hm n) (he n)

theorem simJointStopped [MeasurableEq E] (P : Presentation S E)
    (hrev : S.Reversible) (h : P.Realizes π ρ K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hH : 0 ≤ H) (Q : Fin a → Stopped P H) :
    JointLimit P.targetLaw (fun i n ζ => (Q i).traceObserved n (P.simSequence D n ζ))
      (fun i => P.targetCentre (Q i).comparison)
      (P.targetReportCov K (fun i => (Q i).comparison)) :=
  traceJointStopped P hrev h hH Q (P.measurable_simSequence hD)
    (P.simSequence_law_eq_ae h hinv hD hl)

namespace Payoff
variable (g : Payoff P)

theorem simIndex_identDistrib (h : P.Realizes π ρ K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (δ : ℝ) (n : ℕ) :
    IdentDistrib (g.index δ n) (fun ζ => g.traceIndex δ n (P.simSequence D n ζ))
      (P.targetLaw n) (P.targetLaw n) :=
  readout_identDistrib P n (P.measurable_simSequence hD n)
    (P.simSequence_law_eq_ae h hinv hD hl n) (g.measurable_traceIndex δ n)
    (g.traceIndex_draw δ n)

theorem simObserved_identDistrib (h : P.Realizes π ρ K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (δ : ℝ) {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    IdentDistrib (g.observed δ f n) (fun ζ => g.traceObserved δ f n (P.simSequence D n ζ))
      (P.targetLaw n) (P.targetLaw n) :=
  readout_identDistrib P n (P.measurable_simSequence hD n)
    (P.simSequence_law_eq_ae h hinv hD hl n) (g.measurable_traceObserved δ hf n)
    (g.traceObserved_draw δ f n)

variable [MeasurableEq E]

theorem simIndex_lln (hrev : S.Reversible) (h : P.Realizes π ρ K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hδ : 0 < δ) (ht : 0 < t) (heq : g.gapCentre δ t = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.targetLaw n {ζ |
      ε ≤ |(g.traceIndex δ n (P.simSequence D n ζ) : ℝ) / population n - t|}) atTop (𝓝 0) := by
  apply (g.index_lln hrev hδ ht heq hε).congr
  intro n
  exact (g.simIndex_identDistrib h hinv hD hl δ n).measure_mem_eq
    (s := {k : ℕ | ε ≤ |(k : ℝ) / population n - t|}) (Set.to_countable _).measurableSet

/-- The implemented stop succeeds on every input. The actual evidence
has the deterministic crossing variance, including at zero variance. -/
theorem simStoppedEvidenceCLT (hrev : S.Reversible) (h : P.Realizes π ρ K)
    (hinv : ∀ i, (K i).Invariant π) (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hδ : 0 < δ) :
    let z := ∫ y, g.value y ∂P.prior
    let X := P.simSequence D
    let I := fun n ζ => g.traceIndex δ n (X n ζ)
    let Y := fun n ζ => g.traceObserved δ g.value n (X n ζ)
    ∃ t : ℝ, 0 < t ∧ g.gapCentre δ t = 0 ∧
      (∀ s : ℝ, 0 < s → g.gapCentre δ s = 0 → s = t) ∧
      (∀ n ζ, g.traceClears δ n (X n ζ) (I n ζ) ∧
        ∀ k < I n ζ, ¬ g.traceClears δ n (X n ζ) k) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.targetLaw n
        {ζ | ε ≤ |(I n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) ∧
      let v := P.targetTotalCov K t g.value t g.value
      0 ≤ v ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
        atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
        atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  intro z X I Y
  obtain ⟨t,ht,heq,hu⟩ := g.crossing hδ
  obtain ⟨hv,hw,hb,hc⟩ := g.clt hrev h hδ ht heq g.measurable g.bounded
  have hi := g.simObserved_identDistrib h hinv hD hl δ g.measurable
  have hs (n : ℕ) := (hi n).comp
    (show Measurable (fun x : ℝ => Real.sqrt (population n) * (x - z)) by fun_prop)
  refine ⟨t,ht,heq,hu,fun n ζ => g.traceIndex_first hδ n (X n ζ),
    fun _ hε => g.simIndex_lln hrev h hinv hD hl hδ ht heq hε, hv,
    ⟨fun n => (hs n).aemeasurable_snd, hw.aemeasurable_limit,
      hw.tendsto.congr fun n => Subtype.ext (hs n).map_eq⟩,
    hb.congr fun n => ?_, hc.congr fun n => ?_⟩
  · rw [(hi n).integral_eq]
  · rw [(hi n).variance_eq]

end Payoff
end ParticleReview.Conull
