module

public import ParticleConullRead
public import ParticleConullNative

/-! # Passing all finite-list conclusions to another implementation -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open NestedSampling.RankPresentation (Sequence)
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E) {π : Measure E} {z : E → ℝ}
    {K : Fin M.T → Kernel E E} {H : ℝ}

/-- Only the law of the labelled sequence matters for this transfer. -/
theorem trace_identDistrib (Q : Fin a → TargetReport E H) (n : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Sequence E n} (hm : Measurable X)
    (he : μ.map X = (P.targetLaw n).map (P.simSequence P.draw n)) :
    IdentDistrib (fun ζ i => P.targetStatistic (Q i) n ζ)
      (fun ω i => P.traceStatistic (Q i) n (X ω)) (P.targetLaw n) μ := by
  let F := fun s i => P.traceStatistic (Q i) n s
  have hf : Measurable F := Measurable.of_eval fun i => P.measurable_traceStatistic _ _
  have h0 : (fun ζ i => P.targetStatistic (Q i) n ζ) = F ∘ P.simSequence P.draw n :=
    funext fun ζ => funext fun i => (P.traceStatistic_draw (Q i) n ζ).symm
  refine ⟨(Measurable.of_eval fun i => P.measurable_targetStatistic (Q i) n).aemeasurable,
    (hf.comp hm).aemeasurable,?_⟩
  change (P.targetLaw n).map _ = μ.map (F ∘ X)
  rw [h0, ← Measure.map_map hf (P.measurable_simSequence P.measurable_draw n),
    ← Measure.map_map hf hm, he]

variable [MeasurableEq E]

theorem traceJointCLT (hrev : S.Reversible) (h : P.Realizes π z K)
    (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) (hQ : ∀ i, P.Supported (Q i))
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → Sequence E n} (hm : ∀ n, Measurable (X n))
    (he : ∀ n, (μ n).map (X n) = (P.targetLaw n).map (P.simSequence P.draw n)) :
    JointLimit μ (fun i n ω => P.traceStatistic (Q i) n (X n ω))
      (fun i => P.targetCentre (Q i)) (P.targetReportCov K Q) :=
  (P.supportedJointCLT hrev h hH Q hQ).transfer fun n => P.trace_identDistrib Q n (hm n) (he n)

/-- An independently supplied implementation need not admit a coupling
with the reversible smooth schedule using the same primitive noise. -/
theorem simJointCLT (hrev : S.Reversible) (h : P.Realizes π z K)
    {D : Fin M.T → E → Point d × ℝ → E}
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i y, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) (hQ : ∀ i, P.Supported (Q i)) :
    JointLimit P.targetLaw (fun i n ζ => P.traceStatistic (Q i) n (P.simSequence D n ζ))
      (fun i => P.targetCentre (Q i)) (P.targetReportCov K Q) :=
  P.traceJointCLT hrev h hH Q hQ (P.measurable_simSequence hD) (P.simSequence_law_eq h hD hl)

end ParticleReview.Conull.Presentation
