module

public import RankRecordCLT
public import RankNativeRows
public import RankInterpolation
import FluidTrim

/-! # Record path convergence under the target product law

The target path is constructed from an iid target cloud and fresh event blocks.
Each row agrees with the coupled row after applying the input map. This
identity transfers the whole path law, including the time-zero record. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

def targetRecordAt (n : ℕ) (ζ : TargetNoise M E n) (t : ℝ) (f : E → ℝ) : ℝ :=
  birthInterpolation n ((∑ i, f (ζ.1 i)) / population n)
    (fun j => f (P.targetBirth n ζ j)) t

theorem targetRecordAt_inputs (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : E → ℝ) :
    P.targetRecordAt n (P.inputs n ω) t f = P.recordAt n ω t f := by
  simp only [targetRecordAt, P.targetBirth_inputs]
  rfl

theorem measurable_targetRecordAt (n : ℕ) (t : ℝ) {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun ζ => P.targetRecordAt n ζ t f) := by
  have h0 : Measurable (fun ζ : TargetNoise M E n => (∑ i, f (ζ.1 i)) / population n) :=
    (Finset.measurable_fun_sum _ fun i _ =>
      hf.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _
  have hb (j) := hf.comp (P.measurable_targetBirth n j)
  have hs := h0.add ((Finset.measurable_fun_sum (Finset.range (completed n t))
    (fun j _ => hb (j+1))).div_const (population n))
  by_cases h : population n * t - completed n t = 0
  · simp only [targetRecordAt, birthInterpolation, ite_eq_left h]
    exact hs
  · simp only [targetRecordAt, birthInterpolation, ite_eq_right h]
    exact hs.add (((hb _).const_mul _).div_const _)

theorem continuous_fluidRecordMean {H : ℝ} (hH : 0 ≤ H)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    Continuous (fun t : ClockInterval H => P.fluidRecordMean t f) := by
  have hm := hf.comp P.measurable_encode
  have hb : ∀ x, |(f ∘ P.encode) x| ≤ bf.choose := fun x => bf.choose_spec _
  have hi := intervalIntegrable_fluidInflow M hH hm hb
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hH] at hc
  have he (t : ClockInterval H) := fluidRecordMean_eq_prior_add_inflow M t.2.1 hm hb
  simp_rw [fun t => P.fluidRecordMean_eq t hf, he]
  exact continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hc)

def targetRecordPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (ζ : TargetNoise M E n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => Real.sqrt (population n) * (P.targetRecordAt n ζ t f - P.fluidRecordMean t f),
    ((continuous_birthInterpolation n _ _ hH).sub (P.continuous_fluidRecordMean hH hf bf)).const_mul _⟩

theorem targetRecordPath_inputs (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ y, |f y| ≤ B)
    (ω : Noise M.toSamplerData n) :
    P.targetRecordPath n hH hf bf (P.inputs n ω) = P.fixedRecordPath n hH hf bf ω := by
  ext t
  simp only [targetRecordPath, ContinuousMap.coe_mk, P.targetRecordAt_inputs,
    P.fixedRecordPath_apply, centeredRecord]

theorem measurable_targetRecordPath (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : E → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ y, |f y| ≤ B) :
    Measurable (P.targetRecordPath n hH hf bf) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((P.measurable_targetRecordAt n t hf).sub measurable_const).const_mul _

/-- All finite lists of bounded measurable target tests, with the uniform
topology on each closed time interval. The covariance uses the lifted tests. -/
def TargetRecordCLT {H : ℝ} (hH : 0 ≤ H) : Prop :=
  ∀ (a : ℕ) (g : Fin a → E → ℝ) (hg : ∀ i, Measurable (g i))
    (bg : ∀ i, ∃ B : ℝ, ∀ y, |g i y| ≤ B),
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ζ => ContinuousMap.pi (fun i =>
        P.targetRecordPath n hH (hg i) (bg i) ζ)) atTop id P.targetLaw Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure =
          multivariateGaussian 0 (S.xiCovMatrix t (fun j => g (i j) ∘ P.encode))

theorem targetRecord_clt (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) : P.TargetRecordCLT hH := by
  intro a g hg bg
  obtain ⟨Q,hQ,hcov⟩ := P.recordPath_clt hrev hH a g hg bg
  let X n (ζ : TargetNoise M E n) := ContinuousMap.pi (fun i =>
    P.targetRecordPath n hH (hg i) (bg i) ζ)
  have hm (n) : Measurable (X n) :=
    ContinuousMap.measurable_iff_eval.mpr fun t => Measurable.of_eval fun i =>
      (ContinuousMap.measurable_eval t).comp (P.measurable_targetRecordPath n hH (hg i) (bg i))
  refine ⟨Q, ⟨fun n => (hm n).aemeasurable, aemeasurable_id, hQ.tendsto.congr fun n => ?_⟩, hcov⟩
  apply Subtype.ext
  change (runLaw M.toSamplerData n).map _ = (P.targetLaw n).map (X n)
  rw [← (P.measurePreserving_inputs n).map_eq, Measure.map_map (hm n)
    (P.measurePreserving_inputs n).measurable]
  congr 1
  funext ω
  simp only [Function.comp_apply, X, P.targetRecordPath_inputs]

theorem lineJump_targetRecord_clt (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    (lineJump M).TargetRecordCLT hH :=
  (lineJump M).targetRecord_clt (RefreshSchedule.seedFreeRedraw_reversible M) hH

end NestedSampling.RankPresentation
