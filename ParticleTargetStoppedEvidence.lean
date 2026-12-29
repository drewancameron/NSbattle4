module

public import ParticleTargetStop
public import ParticlePayoffScalar

/-! # The actual stopped target evidence

The uncapped first strict hit is almost surely finite on each target
row. Its deterministic comparison time is the unique interior zero of
the target payoff gap. The centred completed total uses that mark's
target integral, with the native variance at the crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] {P : RankPresentation S E} {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E} {δ t : ℝ}

theorem TargetPayoff.clt (g : TargetPayoff P) (hrev : S.Reversible) (h : P.Realizes π L K)
    (hδ : 0 < δ) (ht : 0 < t) (heq : g.gapCentre δ t = 0)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |(f ∘ P.encode) x| ≤ C) :
    let v := targetTotalCov P K t f t f
    let z := ∫ y, f y ∂P.prior
    let Y := g.observed δ f
    0 ≤ v ∧
    TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
      atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  rw [targetTotalCov_eq P h ht.le ht.le hf hf]
  intro v z Y
  rw [gapCentre_eq] at heq
  obtain ⟨hv,hw,hb,hc⟩ := g.lift.clt S hrev hδ ht heq (hf.comp P.measurable_encode) bf.choose_spec
  have hz : z = ∫ x, (f ∘ P.encode) x ∂M.prior :=
    integral_map P.measurable_encode.aemeasurable hf.aestronglyMeasurable
  have hm (n) : Measurable (Y n) := g.measurable_observed δ hf n
  have he (n) : Y n ∘ P.inputs n = g.lift.observed S hδ (f ∘ P.encode) n :=
    funext (g.observed_inputs hδ f n)
  refine ⟨hv,?_,hb.congr fun n => ?_,hc.congr fun n => ?_⟩
  · refine targetLaw_convergence P (fun n => ((hm n).sub_const _).const_mul _) ?_ hw
    intro n ω
    rw [hz]
    exact congrArg (fun y => Real.sqrt (population n) * (y - ∫ x, (f ∘ P.encode) x ∂M.prior))
      (congrFun (he n) ω)
  · rw [← (P.measurePreserving_inputs n).map_eq,
      integral_map (P.measurePreserving_inputs n).measurable.aemeasurable
        (hm n).aestronglyMeasurable,hz]
    simp only [Y,g.observed_inputs hδ]
  · rw [← (P.measurePreserving_inputs n).map_eq,
      variance_map (hm n).aemeasurable (P.measurePreserving_inputs n).measurable.aemeasurable,he]

/-- The stopping payoff and reported mark here are both the actual target
likelihood. Realizes identifies π with P.prior and L with P.likelihood,
as well as specifying the attempt laws. The time statement is consistency only. -/
theorem targetStoppedEvidenceCLT (P : RankPresentation S E) (hrev : S.Reversible)
    (h : P.Realizes π L K) (hδ : 0 < δ) :
    let g := TargetPayoff.likelihood P
    let z := ∫ y, P.likelihood y ∂P.prior
    let Y := g.observed δ P.likelihood
    ∃ t : ℝ, 0 < t ∧ g.gapCentre δ t = 0 ∧
      (∀ s : ℝ, 0 < s → g.gapCentre δ s = 0 → s = t) ∧
      (∀ n, ∀ᵐ ζ ∂P.targetLaw n, g.clears δ n ζ (g.index δ n ζ) ∧
        ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.targetLaw n
        {ζ | ε ≤ |(g.index δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) ∧
      let v := targetTotalCov P K t P.likelihood t P.likelihood
      0 ≤ v ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
        atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
        atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  intro g z Y
  obtain ⟨t,ht,heq,hu⟩ := g.crossing hδ
  exact ⟨t,ht,heq,hu,g.index_first hδ,fun _ hε => g.index_lln hrev hδ ht heq hε,
    g.clt hrev h hδ ht heq P.measurable_likelihood (targetLikelihood_bounded P)⟩

end ParticleReview
