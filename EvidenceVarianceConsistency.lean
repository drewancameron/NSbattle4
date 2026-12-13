module

public import EvidenceVarianceSampling
public import EvidenceInnerSimulation

/-! # Consistency of the simulated scalar C1 variance estimator (70) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option synthInstance.maxSize 512
namespace NestedSampling
open EvidenceAuxiliary
variable {d m l : ℕ}

/-- C1 (24) uses the ceiling of the fourth root of the physical population. -/
def evidenceInnerSize (n : ℕ) : ℕ := ⌈Real.sqrt (Real.sqrt (n+2 : ℝ))⌉₊

theorem evidenceInnerSize_pos (n : ℕ) : 0 < evidenceInnerSize n :=
  Nat.ceil_pos.mpr (by positivity)

private theorem physicalSize_tendsto : Tendsto (fun n : ℕ => (n+2 : ℝ)) atTop atTop :=
  Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (2:ℝ)))

theorem tendsto_evidenceInnerSize : Tendsto evidenceInnerSize atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp physicalSize_tendsto))

abbrev EvidenceSamplingRow (M : Model d) (n : ℕ) :=
  SamplingRow M n (n+2) (evidenceInnerSize n) (EvidenceInnerNoise M)

abbrev EvidenceCalibrationSample (_M : Model d) (H : ℝ) (n : ℕ) :=
  Fin (evidenceCalibrationSize H n) → Point d

abbrev evidenceSamplingLaw (M : Model d) (H : ℝ) (n : ℕ) :=
  samplingRowLaw M n H (n+2) (evidenceInnerSize n) (evidenceInnerLaw M)

abbrev evidenceFitLaw (M : Model d) (H : ℝ) (n : ℕ) : Measure (EvidenceCalibrationSample M H n) :=
  Measure.pi fun _ => M.prior

/-- Equation (54), with independent prior calibration, the original run's
initial positions, and the actual common-stream response simulator (47). -/
def fittedRowVariance (M : Model d) (H : ℝ) (n : ℕ)
    (p : EvidenceSamplingRow M n × EvidenceCalibrationSample M H n) : ℝ :=
  sampledVariance M p.2 n H (n+2) (evidenceInnerSize n)
    (fun q => evidenceInnerDraw M p.2 H q.1.1 q.1.2 q.2) p.1

theorem measurable_fittedRowVariance (M : Model d) (H : ℝ) (n : ℕ) :
    Measurable (fittedRowVariance M H n) := by
  apply measurable_sampledVariance M n H (n+2) (evidenceInnerSize n) measurable_snd _ measurable_fst
  exact measurable_evidenceInnerDraw M (measurable_snd.comp measurable_fst) measurable_const
    (measurable_fst.comp (measurable_fst.comp measurable_snd))
    (measurable_snd.comp (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd)

private theorem sampled_minus_calibrated (M : Model d) {H : ℝ} (hH : 0 < H) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ((evidenceSamplingLaw M H n).prod (evidenceFitLaw M H n))
      {p | 2*t + (1+H)*(1+H)^2/(evidenceInnerSize n) ≤
        |fittedRowVariance M H n p - calibratedEvidenceVariance M H p.2|} ≤
        ENNReal.ofReal (40*(1+H)^4/(n+2)/t^2) + ENNReal.ofReal (H^2*(1+H)^4/(n+2)/t^2) := by
  have hn : 0 < n+2 := by omega
  have hm : 0 < evidenceCalibrationSize H n := hn.trans_le (le_max_left _ _)
  have := birthLaw_probability M hH (n+2) (evidenceInnerSize n) (evidenceInnerLaw M)
  have hs : MeasurableSet {p | 2*t + (1+H)*(1+H)^2/(evidenceInnerSize n) ≤
        |fittedRowVariance M H n p - calibratedEvidenceVariance M H p.2|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_fittedRowVariance M H n).sub ((measurable_calibratedEvidenceVariance M H).comp measurable_snd)))
  rw [Measure.prod_apply_symm hs]
  let b := ENNReal.ofReal (40*(1+H)^4/(n+2)/t^2) + ENNReal.ofReal (H^2*(1+H)^4/(n+2)/t^2)
  calc
    _ ≤ ∫⁻ _X, b ∂evidenceFitLaw M H n := by
      apply lintegral_mono_ae
      filter_upwards [ae_fittedMass_pos M hm] with X hx
      have hw : Measurable (fun q : (ℝ × Point d) × EvidenceInnerNoise M =>
          evidenceInnerDraw M X H q.1.1 q.1.2 q.2) := measurable_evidenceInnerDraw M measurable_const
        measurable_const (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd
      have h := sampledVariance_tail_le M X hx n hH hn (evidenceInnerSize_pos n) (evidenceInnerLaw M) hw
        (fun q => abs_evidenceInnerDraw_le M X hH.le q.1.1 q.1.2 q.2)
        (fun s hs x => integral_evidenceInnerDraw M X hs x) ht
      simpa only [b, Set.preimage_ofPred_eq, fittedRowVariance, Nat.cast_add, Nat.cast_ofNat] using h
    _ = b := by simp


/-- C1 (70) for the scalar evidence coordinate on the physical sampler
and all independent auxiliary streams with the budgets prescribed in (24). -/
theorem fittedRowVariance_consistent (M : Model d) (tests : Tests M m l) {H : ℝ}
    (hH : 0 < H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((evidenceSamplingLaw M H n).prod (evidenceFitLaw M H n))
      {p | ε ≤ |fittedRowVariance M H n p - limitCov M tests H .evidence H .evidence|}) atTop (𝓝 0) := by
  let t := ε/8
  have ht : 0 < t := by dsimp [t]; positivity
  let C := limitCov M tests H .evidence H .evidence
  have hcal := (calibratedEvidenceVariance_consistent M tests hH.le (half_pos hε)).comp
    (tendsto_evidenceCalibrationSize H)
  have htail (c : ℝ) : Tendsto (fun n : ℕ => ENNReal.ofReal (c / (n+2 : ℝ) / t^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((Tendsto.const_div_atTop physicalSize_tendsto c).div_const (t^2))
  have hend := ((htail (40*(1+H)^4)).add (htail (H^2*(1+H)^4))).add hcal
  simp only [zero_add] at hend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hend
    (Eventually.of_forall fun _ => bot_le) ?_
  have hk := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp tendsto_evidenceInnerSize
  have hsmall := (Tendsto.const_div_atTop hk ((1+H)*(1+H)^2)).eventually (gt_mem_nhds ht)
  filter_upwards [hsmall] with n hn
  change (1+H)*(1+H)^2/(evidenceInnerSize n) < t at hn
  have := birthLaw_probability M hH (n+2) (evidenceInnerSize n) (evidenceInnerLaw M)
  let P := (evidenceSamplingLaw M H n).prod (evidenceFitLaw M H n)
  let D := {p : EvidenceSamplingRow M n × EvidenceCalibrationSample M H n |
    2*t + (1+H)*(1+H)^2/(evidenceInnerSize n) ≤ |fittedRowVariance M H n p - calibratedEvidenceVariance M H p.2|}
  let E := {X : EvidenceCalibrationSample M H n | ε/2 ≤ |calibratedEvidenceVariance M H X - C|}
  have hE : MeasurableSet E := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_calibratedEvidenceVariance M H).sub_const C))
  have hsub : {p | ε ≤ |fittedRowVariance M H n p - C|} ⊆ D ∪ (Prod.snd ⁻¹' E) := by
    intro p hp
    by_contra h
    have h₁ : |fittedRowVariance M H n p - calibratedEvidenceVariance M H p.2| <
        2*t + (1+H)*(1+H)^2/(evidenceInnerSize n) := lt_of_not_ge fun ha => h (Or.inl ha)
    have h₂ : |calibratedEvidenceVariance M H p.2 - C| < ε/2 := lt_of_not_ge fun ha => h (Or.inr ha)
    have h₃ := abs_sub_le (fittedRowVariance M H n p) (calibratedEvidenceVariance M H p.2) C
    change ε ≤ _ at hp
    dsimp [t] at hn h₁
    linarith
  refine (measure_mono (μ := P) hsub).trans ((measure_union_le _ _).trans ?_)
  rw [show P (Prod.snd ⁻¹' E) = evidenceFitLaw M H n E from
    measurePreserving_snd.measure_preimage hE.nullMeasurableSet]
  exact add_le_add (sampled_minus_calibrated M hH n ht) le_rfl

end NestedSampling
