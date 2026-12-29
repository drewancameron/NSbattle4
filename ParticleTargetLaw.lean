module

public import ParticleTargetRows

/-! # Native finite lists of records, strict reports and completed totals

The observable, centring and row law are defined on the target. The matrix
in this first formulation uses the corresponding marks on the smooth
model. Repetitions and zero-variance entries are allowed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview

structure TargetReport (E : Type*) [MeasurableSpace E] (H : ℝ) where
  kind : Kind
  time : ClockInterval H
  mark : E → ℝ
  measurable : Measurable mark
  bounded : ∃ C : ℝ, ∀ y, |mark y| ≤ C
  interior : ∀ i, kind = .threshold i → (time : ℝ) < H

variable {d p : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

def TargetReport.lift (q : TargetReport E H) : Report d H :=
  ⟨q.kind, q.time, q.mark ∘ P.encode, q.measurable.comp P.measurable_encode,
    ⟨q.bounded.choose, fun _ => q.bounded.choose_spec _⟩, q.interior⟩

def targetStatistic (q : TargetReport E H) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M E n) : ℝ :=
  match q.kind with
  | .record => P.targetRecordAt n ζ q.time q.mark
  | .threshold i => P.targetHitValue H q.time q.mark i n ζ
  | .total => P.targetTotalAt q.time q.mark n ζ

def targetFluidMean (t : ℝ) (g : E → ℝ) : ℝ :=
  (∫ y, if P.mass y < r t then g y else 0 ∂P.prior) / r t

def targetCentre (q : TargetReport E H) : ℝ :=
  match q.kind with
  | .record => P.fluidRecordMean q.time q.mark
  | .threshold i =>
    let m := targetFluidMean P q.time q.mark
    if i = 0 then q.time else if i = 1 then r q.time else if i = 2 then m else r q.time * m
  | .total => ∫ y, q.mark y ∂P.prior

def targetValue (q : TargetReport E H) (n : ℕ) (ζ : RankPresentation.TargetNoise M E n) : ℝ :=
  Real.sqrt (population n) * (targetStatistic P q n ζ - targetCentre P q)

theorem targetFluidMean_eq (t : ℝ) {g : E → ℝ} (hg : Measurable g) :
    targetFluidMean P t g = fluidLiveMean M t (g ∘ P.encode) := by
  rw [targetFluidMean, RankPresentation.prior, integral_map P.measurable_encode.aemeasurable
    (Measurable.ite (measurableSet_lt P.measurable_mass measurable_const) hg
      measurable_const).aestronglyMeasurable]
  simp only [fluidLiveMean, cutTest, P.mass_encode, Function.comp_apply]

theorem targetCentre_eq (q : TargetReport E H) :
    targetCentre P q = target M (q.lift P) := by
  simp only [targetCentre, target, TargetReport.lift]
  cases q.kind with
  | record => exact P.fluidRecordMean_eq _ q.measurable
  | threshold i => simp only [targetFluidMean_eq P _ q.measurable, hitCentre]
  | total => exact integral_map P.measurable_encode.aemeasurable q.measurable.aestronglyMeasurable

theorem measurable_targetStatistic (q : TargetReport E H) (n : ℕ) :
    Measurable (targetStatistic P q n) := by
  change Measurable (fun ζ => targetStatistic P q n ζ)
  unfold targetStatistic
  cases q.kind with
  | record => exact P.measurable_targetRecordAt n _ q.measurable
  | threshold i => exact P.measurable_targetHitValue _ _ q.measurable i n
  | total => exact P.measurable_targetTotalAt _ q.measurable n

theorem measurable_targetValue (q : TargetReport E H) (n : ℕ) : Measurable (targetValue P q n) :=
  ((measurable_targetStatistic P q n).sub_const _).const_mul _

theorem targetStatistic_inputs (q : TargetReport E H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    targetStatistic P q n (P.inputs n ω) = statistic S (q.lift P) n ω := by
  simp only [targetStatistic, statistic, TargetReport.lift]
  cases q.kind with
  | record => exact (P.targetRecordAt_inputs n ω _ _).trans (P.recordAt_eq n ω _ _)
  | threshold i => exact P.targetHitValue_inputs _ _ _ _ n ω
  | total => exact P.targetTotalAt_inputs _ _ n ω

theorem targetValue_inputs (q : TargetReport E H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    targetValue P q n (P.inputs n ω) = reportValue S (q.lift P) n ω := by
  rw [targetValue, targetStatistic_inputs, targetCentre_eq, reportValue_eq]

/-- A3 and T2, finite lists on the target input law. The two original-scale
conclusions use the actual means and covariances, including misses. -/
theorem targetJointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → TargetReport E H) :
    let K := reportCov S (fun i => (Q i).lift P)
    let G := multivariateGaussian 0 K
    K.PosSemidef ∧
    TendstoInDistribution (fun n ζ => WithLp.toLp 2 (fun i => targetValue P (Q i) n ζ))
      atTop id P.targetLaw G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ζ => ∏ a, targetValue P (Q (j a)) n ζ) (P.targetLaw n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ζ, ∏ a, targetValue P (Q (j a)) n ζ ∂P.targetLaw n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (targetStatistic P (Q i) n) 2 (P.targetLaw n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ζ, targetStatistic P (Q i) n ζ ∂P.targetLaw n) - targetCentre P (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (targetStatistic P (Q i) n)
      (targetStatistic P (Q j) n) (P.targetLaw n)) atTop (𝓝 (K i j))) := by
  intro K G
  obtain ⟨hs,hw,hm,hi,hb,hc⟩ := jointCLT S hrev hH (fun i => (Q i).lift P)
  have hP := P.measurePreserving_inputs
  have hX (n : ℕ) : Measurable (fun ζ => WithLp.toLp 2 (fun i => targetValue P (Q i) n ζ)) :=
    (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (Measurable.of_eval (fun i => measurable_targetValue P (Q i) n))
  have he (i n) : targetStatistic P (Q i) n ∘ P.inputs n = statistic S ((Q i).lift P) n :=
    funext (targetStatistic_inputs P _ _)
  refine ⟨hs,⟨fun n => (hX n).aemeasurable,aemeasurable_id,hw.tendsto.congr fun n => ?_⟩,
    ?_,?_,?_,?_⟩
  · apply Subtype.ext
    change (runLaw M.toSamplerData n).map _ =
      (P.targetLaw n).map (fun ζ => WithLp.toLp 2 (fun i => targetValue P (Q i) n ζ))
    rw [← (hP n).map_eq, Measure.map_map (hX n) (hP n).measurable]
    congr 1
    funext ω
    simp only [Function.comp_apply, targetValue_inputs]
  · intro k j
    have hprod (n) : Measurable (fun ζ => ∏ a, targetValue P (Q (j a)) n ζ) :=
      Finset.measurable_fun_prod _ fun _ _ => measurable_targetValue P _ _
    refine ⟨fun n => ?_,(hm k j).2.1,(hm k j).2.2.congr fun n => ?_⟩
    · apply ((hP n).integrable_comp (hprod n).aestronglyMeasurable).mp
      simpa only [Function.comp_def,targetValue_inputs] using (hm k j).1 n
    · rw [← (hP n).map_eq,integral_map (hP n).measurable.aemeasurable
        (hprod n).aestronglyMeasurable]
      simp only [targetValue_inputs]
  · intro i n
    rw [← (hP n).map_eq, memLp_map_measure_iff (measurable_targetStatistic P _ _).aestronglyMeasurable
      (hP n).measurable.aemeasurable, he]
    exact hi i n
  · intro i
    apply (hb i).congr
    intro n
    rw [← (hP n).map_eq, integral_map (hP n).measurable.aemeasurable
      (measurable_targetStatistic P _ _).aestronglyMeasurable, targetCentre_eq]
    simp only [targetStatistic_inputs]
  · intro i j
    apply (hc i j).congr
    intro n
    rw [← (hP n).map_eq, covariance_map (measurable_targetStatistic P _ _).aestronglyMeasurable
      (measurable_targetStatistic P _ _).aestronglyMeasurable (hP n).measurable.aemeasurable,
      he,he]

end ParticleReview
