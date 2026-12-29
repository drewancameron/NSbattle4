module

public import ParticleConullCovariance
public import ParticleConullStop
public import ParticlePayoffScalar

/-! # Stopped totals and evidence on the target row

The positive payoff selects the first strict stop. The reported total may
use a different signed mark. Its limiting variance uses the target kernels
at the deterministic crossing time.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Conull.Payoff
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] [MeasurableEq E] {P : Presentation S E} {π : Measure E}
    {ρ : E → ℝ} {K : Fin M.T → Kernel E E} {δ t : ℝ} (g : Payoff P)

theorem observed_identDistrib (hrev : S.Reversible) (hδ : 0 < δ)
    {f : E → ℝ} (hf : Measurable f) (n : ℕ) :
    IdentDistrib (g.lift.observed S hδ (f ∘ P.encode) n) (g.observed δ f n)
      (runLaw M.toSamplerData n) (P.targetLaw n) := by
  have hi := P.measurePreserving_inputs n
  have hm := g.measurable_observed δ hf n
  refine ⟨(g.lift.measurable_observed S hδ (hf.comp P.measurable_encode) n).aemeasurable,
    hm.aemeasurable,?_⟩
  rw [← hi.map_eq, Measure.map_map hm hi.measurable]
  exact (Measure.map_congr (g.observed_inputs_ae hrev hδ f n)).symm

theorem clt (hrev : S.Reversible) (h : P.Realizes π ρ K)
    (hδ : 0 < δ) (ht : 0 < t) (heq : g.gapCentre δ t = 0)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    let v := P.targetTotalCov K t f t f
    let z := ∫ y, f y ∂P.prior
    let Y := g.observed δ f
    0 ≤ v ∧
    TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
      atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
      atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  have hz : (∫ y, f y ∂P.prior) = ∫ x, (f ∘ P.encode) x ∂M.prior :=
    integral_map P.measurable_encode.aemeasurable hf.aestronglyMeasurable
  rw [P.targetTotalCov_eq hrev h ht.le ht.le hf hf, hz]
  intro v z Y
  rw [gapCentre_eq] at heq
  obtain ⟨hv,hw,hb,hc⟩ := g.lift.clt S hrev hδ ht heq (hf.comp P.measurable_encode)
    (C := bf.choose) (fun x => bf.choose_spec (P.encode x))
  have hi := g.observed_identDistrib hrev hδ hf
  have hs (n : ℕ) := (hi n).comp
    (show Measurable (fun x : ℝ => Real.sqrt (population n) * (x - z)) by fun_prop)
  refine ⟨hv,⟨fun n => (hs n).aemeasurable_snd,hw.aemeasurable_limit,
    hw.tendsto.congr fun n => Subtype.ext (hs n).map_eq⟩,hb.congr fun n => ?_,
    hc.congr fun n => ?_⟩
  · rw [(hi n).integral_eq]
  · rw [(hi n).variance_eq]

/-- Use the same positive payoff for stopping and evidence. The index limit
is consistency at the unique positive crossing of the target gap. -/
theorem stoppedEvidenceCLT (hrev : S.Reversible) (h : P.Realizes π ρ K) (hδ : 0 < δ) :
    let z := ∫ y, g.value y ∂P.prior
    let Y := g.observed δ g.value
    ∃ t : ℝ, 0 < t ∧ g.gapCentre δ t = 0 ∧
      (∀ s : ℝ, 0 < s → g.gapCentre δ s = 0 → s = t) ∧
      (∀ n, ∀ᵐ ζ ∂P.targetLaw n, g.clears δ n ζ (g.index δ n ζ) ∧
        ∀ k < g.index δ n ζ, ¬ g.clears δ n ζ k) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P.targetLaw n
        {ζ | ε ≤ |(g.index δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) ∧
      let v := P.targetTotalCov K t g.value t g.value
      0 ≤ v ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - z))
        atTop id P.targetLaw (gaussianReal 0 v.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂P.targetLaw n) - z))
        atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (P.targetLaw n)) atTop (𝓝 v) := by
  intro z Y
  obtain ⟨t,ht,heq,hu⟩ := g.crossing hδ
  exact ⟨t,ht,heq,hu,g.index_first hδ,fun _ hε => g.index_lln hrev hδ ht heq hε,
    g.clt hrev h hδ ht heq g.measurable g.bounded⟩

end ParticleReview.Conull.Payoff
