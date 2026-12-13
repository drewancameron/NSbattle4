module

public import EvidenceOuterConcentration

/-! # C1 initial sampling on the original run (52, 64, 68) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.EvidenceAuxiliary
open EvidenceBounds
variable {d m K : ℕ} {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

abbrev InitialStreams (n K : ℕ) (Ω : Type*) := Label n → Fin K → Ω

abbrev initialStreamLaw (n K : ℕ) (ν : Measure Ω) :=
  Measure.pi fun _ : Label n => Measure.pi fun _ : Fin K => ν

/-- Each recorded initial label is paired with its own independent inner streams. -/
def initialEstimate (M : Model d) (n K : ℕ) (W : Point d × Ω → ℝ)
    (p : Noise M.toSamplerData n × InitialStreams n K Ω) : ℝ :=
  sampleVariance (n+2) (noisy K W) (fun i => (p.1.1 i,p.2 i))

theorem measurable_initialEstimate (M : Model d) (n K : ℕ)
    {W : A → Point d × Ω → ℝ} (hW : Measurable (Function.uncurry W))
    {p : A → Noise M.toSamplerData n × InitialStreams n K Ω} (hp : Measurable p) :
    Measurable (fun a => initialEstimate M n K (W a) (p a)) := by
  let U (i : Label n) (y : A) := noisy K (W y) ((p y).1.1 i,(p y).2 i)
  have hU (i : Label n) : Measurable (U i) := by
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro j _
    exact hW.comp (measurable_id.prodMk (((hp.fst.fst.eval (a := i))).prodMk
      ((hp.snd.eval (a := i)).eval (a := j))))
  have hmean : Measurable (fun y => (∑ i, U i y) / ((n+2 : ℕ) : ℝ)) :=
    (Finset.measurable_fun_sum _ fun i _ => hU i).div_const _
  exact (Finset.measurable_fun_sum _ fun i _ => ((hU i).sub hmean).pow_const 2).div_const _

private theorem pairedInitial_preserving (M : Model d) (n K : ℕ) (ν : Measure Ω)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Noise M.toSamplerData n × InitialStreams n K Ω =>
      fun i => (p.1.1 i,p.2 i))
      ((runLaw M.toSamplerData n).prod (initialStreamLaw n K ν))
      (Measure.pi fun _ : Label n => M.prior.prod (Measure.pi fun _ : Fin K => ν)) := by
  let κ := Measure.pi fun _ : Fin K => ν
  have h₁ : MeasurePreserving Prod.fst (runLaw M.toSamplerData n)
      (Measure.pi fun _ : Label n => M.prior) := measurePreserving_fst
  have h₂ := (measurePreserving_arrowProdEquivProdArrow (Point d) (Fin K → Ω) (Label n)
    (fun _ => M.prior) (fun _ => κ)).symm (MeasurableEquiv.arrowProdEquivProdArrow ..)
  exact h₂.comp (h₁.prod (MeasurePreserving.id (initialStreamLaw n K ν)))

/-- The conditional expectation of the Bessel-corrected initial estimator. -/
def initialNoisyVariance (M : Model d) (K : ℕ) (ν : Measure Ω) (W : Point d × Ω → ℝ) : ℝ :=
  variance (noisy K W) (M.prior.prod (Measure.pi fun _ : Fin K => ν))

theorem initialEstimate_tail_le (M : Model d) (n : ℕ) (hK : 0 < K) (ν : Measure Ω)
    [IsProbabilityMeasure ν] {W : Point d × Ω → ℝ} (hW : Measurable W)
    {B : ℝ} (hB : ∀ p, |W p| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ((runLaw M.toSamplerData n).prod (initialStreamLaw n K ν))
      {p | ε ≤ |initialEstimate M n K W p - initialNoisyVariance M K ν W|} ≤
      ENNReal.ofReal (40*B^4/(n+2)/ε^2) := by
  have hn : 1 < n+2 := by omega
  have hb := noisy_bb K (show BB W from ⟨hW,B,hB⟩)
  let μ := M.prior.prod (Measure.pi fun _ : Fin K => ν)
  have hs : MeasurableSet {p | ε ≤ |sampleVariance (n+2) (noisy K W) p - variance (noisy K W) μ|} :=
    measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((sampleVariance_bb hn hb).meas.sub_const (initialNoisyVariance M K ν W)))
  have ht := sampleVariance_tail_le hn μ hb.meas
    (fun p => abs_average_le hK (fun z => hB (p.1,z)) p.2) hε
  exact ((pairedInitial_preserving M n K ν).measure_preimage hs.nullMeasurableSet).le.trans
    (by simpa only [μ,Nat.cast_add,Nat.cast_ofNat] using ht)

theorem initialEstimate_bias_le (M : Model d) (hK : 0 < K) (ν : Measure Ω)
    [IsProbabilityMeasure ν] {W : Point d × Ω → ℝ} (hW : Measurable W)
    {B : ℝ} (hB : ∀ p, |W p| ≤ B) {f : Point d → ℝ}
    (hmean : ∀ x, (∫ z, W (x,z) ∂ν) = f x) :
    |initialNoisyVariance M K ν W - testCov (fun g => ∫ x, g x ∂M.prior) f f| ≤ B^2/K := by
  rw [initialNoisyVariance, noisy_variance M.prior ν hK ⟨hW,B,hB⟩]
  simp only [hmean, add_sub_cancel_left]
  have hb (x) : variance (fun z => W (x,z)) ν ≤ B^2 := by
    have hl : MemLp (fun z => W (x,z)) 2 ν :=
      .of_bound (hW.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun z => hB (x,z))
    apply (variance_le_expectation_sq hl.aestronglyMeasurable).trans
    have hs (z : Ω) : W (x,z)^2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB (x,z)) 2
    simpa using integral_mono_of_nonneg (μ := ν) (f := fun z => W (x,z)^2)
      (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (B^2)) (ae_of_all _ hs)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => variance_nonneg _ _)),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using integral_mono_of_nonneg (μ := M.prior) (ae_of_all _ fun _ => variance_nonneg _ _)
    (integrable_const (B^2)) (ae_of_all _ hb)

end NestedSampling.EvidenceAuxiliary
