module

public import RecordDomination
public import MetropolisBirth
import BirthMartingale

/-! # Expected accumulated births and survivor predictions (G2T.26) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NestedSampling
variable {d : ℕ}

/-- G2T.26 before the moment bound. Birth k+1 is predicted after its deletion.
Averaging over the row recovers the expected increment of the historical record. -/
theorem integral_sum_survivorBirthMean (M : Model d) (n J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (∑ k ∈ Finset.range J, survivorBirthMean M.toSamplerData
      (live M.toSamplerData n ω k) (ω.2 k).1 f) / population n ∂runLaw M.toSamplerData n) =
    (∫ ω, recordMean M n ω J f ∂runLaw M.toSamplerData n) - ∫ x, f x ∂M.prior := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let g k (ω : Noise D n) := f (birth D n ω (k+1))
  let p k (ω : Noise D n) := survivorBirthMean D (live D n ω k) (ω.2 k).1 f
  have hg (k) : Integrable (g k) μ := (borelBirthLaw D n k f hf ⟨B,hb⟩).2.1
  have hp (k) : Integrable (p k) μ := (borelBirthLaw D n k f hf ⟨B,hb⟩).2.2.1
  have heq (k) : (∫ ω, p k ω ∂μ) = ∫ ω, g k ω ∂μ :=
    (integral_congr_ae (condExp_birth D n k f hf ⟨B,hb⟩)).symm.trans
      (integral_condExp ((deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)))
  have h0 (ω : Noise D n) : liveMean D n ω 0 f = recordMean M n ω 0 f := by
    simp [recordMean,D]
  change (∫ ω, (∑ k ∈ Finset.range J, p k ω) / population n ∂μ) = _
  have hR (ω : Noise D n) : recordMean M n ω J f =
      recordMean M n ω 0 f + (∑ k ∈ Finset.range J, g k ω) / population n := by
    rw [recordMean, ← h0]
  simp_rw [hR]
  rw [integral_add (integrable_recordMean M n 0 hf hb)
    ((integrable_finsetSum _ fun k _ => hg k).div_const _), integral_recordMean_zero M n hf hb]
  rw [integral_div, integral_div, integral_finsetSum _ fun k _ => hp k,
    integral_finsetSum _ fun k _ => hg k]
  simp_rw [heq]
  ring

/-- Row-uniform G2T.26 for bounded nonnegative Borel payoffs, through the ceiling event.
Applied to w² it gives the cumulative predictive-square estimate. -/
theorem integral_sum_survivorBirthMean_le_horizon (M : Model d) (n J : ℕ)
    {H : ℝ} (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) (hn : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (∑ k ∈ Finset.range J, survivorBirthMean M.toSamplerData
      (live M.toSamplerData n ω k) (ω.2 k).1 f) / population n ∂runLaw M.toSamplerData n) ≤
    (Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫ x, f x ∂M.prior := by
  rw [integral_sum_survivorBirthMean M n J hf hb, sub_mul, one_mul]
  exact sub_le_sub_right (integral_recordMean_le_horizon M n J hH hJ hf hn hb) _

/-- The mean measure of the J completed births divided by N, for every Borel set.
This binds the row law before comparison with the prior. -/
theorem normalized_sum_birthLaw_le_row (M : Model d) (n J : ℕ) :
    ENNReal.ofReal (population n)⁻¹ •
        (∑ k ∈ Finset.range J, (runLaw M.toSamplerData n).map
          (fun ω => birth M.toSamplerData n ω (k+1))) ≤
      ENNReal.ofReal ((1 + (2 : ℝ)^M.T / (n+1))^J - 1) • M.prior := by
  let D := M.toSamplerData
  let μ := runLaw D n
  have hN : 0 < population n := by unfold population; positivity
  have hC : 0 ≤ (1 + (2 : ℝ)^M.T / (n+1))^J - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  apply Measure.le_iff.mpr
  intro s hs
  let f : Point d → ℝ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  have hb (x) : |f x| ≤ 1 := by by_cases hx : x ∈ s <;> simp [f,hx]
  have hn : 0 ≤ f := Set.indicator_nonneg fun _ _ => zero_le_one
  have hI (k) : Integrable (fun ω => f (birth D n ω (k+1))) μ :=
    (borelBirthLaw D n k f hf ⟨1,hb⟩).2.1
  have hR (ω : Noise D n) : recordMean M n ω J f =
      recordMean M n ω 0 f + (∑ k ∈ Finset.range J, f (birth D n ω (k+1))) / population n := by
    simp [recordMean,D]
  have h := integral_recordMean_le M n J hf hn hb
  simp_rw [hR] at h
  rw [integral_add (integrable_recordMean M n 0 hf hb)
    ((integrable_finsetSum _ fun k _ => hI k).div_const _), integral_recordMean_zero M n hf hb,
    integral_div, integral_finsetSum _ fun k _ => hI k] at h
  have hm (k) : Measurable (fun ω : Noise D n => birth D n ω (k+1)) := measurable_birth D n _
  have he (k) : (∫ ω, f (birth D n ω (k+1)) ∂μ) =
      (μ.map (fun ω => birth D n ω (k+1))).real s := by
    rw [← integral_map (hm k).aemeasurable hf.aestronglyMeasurable]
    exact integral_indicator_one hs
  simp_rw [he] at h
  rw [show (∫ x, f x ∂M.prior) = M.prior.real s from integral_indicator_one hs] at h
  rw [Measure.smul_apply, Measure.smul_apply, Measure.finsetSum_apply]
  change ENNReal.ofReal _ * _ ≤ ENNReal.ofReal _ * _
  apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top ..).ne)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hN.le),
    ENNReal.toReal_ofReal hC, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  change (population n)⁻¹ * (∑ k ∈ Finset.range J, (μ.map (fun ω => birth D n ω (k+1))).real s)
      ≤ _ * M.prior.real s
  rw [← div_eq_inv_mul]
  linarith

/-- G2T.26 with the row-uniform constant through the ceiling event. -/
theorem normalized_sum_birthLaw_le_prior (M : Model d) (n J : ℕ)
    {H : ℝ} (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊) :
    ENNReal.ofReal (population n)⁻¹ •
        (∑ k ∈ Finset.range J, (runLaw M.toSamplerData n).map
          (fun ω => birth M.toSamplerData n ω (k+1))) ≤
      ENNReal.ofReal (Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) • M.prior := by
  apply (normalized_sum_birthLaw_le_row M n J).trans
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sub_le_sub_right
    (recordGrowth_le_horizon M n J hH hJ) 1)) _

/-- The actual survivor mixture for birth k+1, after its deletion order is known. -/
def survivorBirthMeasure (D : SamplerData d) (n k : ℕ) (ω : Noise D n) : Measure (Point d) :=
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  (n+1 : ℝ≥0)⁻¹ • ∑ a : Fin (n+1), (metropolisKernel D (D.likelihood (X i)) ^ D.T) (X (i.succAbove a))

/-- Integrating a bounded physical test against the survivor mixture gives its prediction. -/
theorem integral_survivorBirthMeasure (D : SamplerData d) (n k : ℕ) (ω : Noise D n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂survivorBirthMeasure D n k ω) =
      survivorBirthMean D (live D n ω k) (ω.2 k).1 f := by
  let (v : ℝ) : IsMarkovKernel (metropolisKernel D v ^ D.T) := kernelPower_markov _ _
  unfold survivorBirthMeasure survivorBirthMean
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure
    (fun i _ => Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb))]
  simp only [walkTest_eq_kernelPower D _ f hf hb, NNReal.smul_def, NNReal.coe_inv, NNReal.coe_add,
    NNReal.coe_natCast, NNReal.coe_one, smul_eq_mul, div_eq_inv_mul]

/-- Conditional integration for extended nonnegative Borel payoffs, without boundedness. -/
theorem lintegral_survivorBirthMeasure (D : SamplerData d) (n k : ℕ)
    {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ x, f x ∂survivorBirthMeasure D n k ω ∂runLaw D n) =
      ∫⁻ x, f x ∂(runLaw D n).map (fun ω => birth D n ω (k+1)) := by
  let μ := runLaw D n
  let X := ProofPlan.deletionHistory D n k
  let Y := fun ω => birth D n ω (k+1)
  let κ := condDistrib Y X μ
  have hX : Measurable X := by unfold X ProofPlan.deletionHistory; fun_prop
  have hY : Measurable Y := measurable_birth D n _
  have hκ : (fun ω => κ (X ω)) =ᵐ[μ] survivorBirthMeasure D n k := condDistrib_birth D n k
  calc
    _ = ∫⁻ ω, ∫⁻ x, f x ∂κ (X ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with ω heq using congrArg (fun m : Measure (Point d) => ∫⁻ x, f x ∂m) heq.symm
    _ = ∫⁻ v, ∫⁻ x, f x ∂κ v ∂μ.map X := (lintegral_map hf.lintegral_kernel hX).symm
    _ = ∫⁻ x, f x ∂(μ.map X).bind κ := (Measure.lintegral_bind κ.aemeasurable hf.aemeasurable).symm
    _ = _ := by rw [show (μ.map X).bind κ = μ.map Y from condDistrib_comp_map hX.aemeasurable hY.aemeasurable]

/-- The accumulated historical increment consists of the J actual births, also for
nonnegative unbounded tests. Both sides omit the initial sample. -/
theorem lintegral_accumulated_births (D : SamplerData d) (n J : ℕ)
    {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∑ k ∈ Finset.range J, f (birth D n ω (k+1)) ∂runLaw D n) =
      ∑ k ∈ Finset.range J, ∫⁻ ω, ∫⁻ x, f x ∂survivorBirthMeasure D n k ω ∂runLaw D n := by
  rw [lintegral_finsetSum (Finset.range J) (f := fun k ω => f (birth D n ω (k+1)))
    (fun k _ => hf.comp (measurable_birth D n _))]
  simp_rw [lintegral_survivorBirthMeasure _ _ _ hf, lintegral_map hf (measurable_birth D n _)]

/-- The row-specific predictive bound in G2T.26 for unbounded nonnegative Borel tests. -/
theorem lintegral_sum_survivorBirthMeasure_le_row (M : Model d) (n J : ℕ)
    {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (population n)⁻¹ *
        (∑ k ∈ Finset.range J, ∫⁻ ω, ∫⁻ x, f x ∂survivorBirthMeasure M.toSamplerData n k ω
          ∂runLaw M.toSamplerData n) ≤
      ENNReal.ofReal ((1 + (2 : ℝ)^M.T / (n+1))^J - 1) * ∫⁻ x, f x ∂M.prior := by
  simp_rw [lintegral_survivorBirthMeasure _ _ _ hf]
  have h := lintegral_mono' (normalized_sum_birthLaw_le_row M n J) (le_refl f)
  simpa only [lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure] using h

/-- G2T.26 for all nonnegative Borel tests. In particular f=|w|² may be unbounded:
if w is in prior L², the accumulated predictive second moments are finite. -/
theorem lintegral_sum_survivorBirthMeasure_le_horizon (M : Model d) (n J : ℕ)
    {H : ℝ} (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊)
    {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (population n)⁻¹ *
        (∑ k ∈ Finset.range J, ∫⁻ ω, ∫⁻ x, f x ∂survivorBirthMeasure M.toSamplerData n k ω
          ∂runLaw M.toSamplerData n) ≤
      ENNReal.ofReal (Real.exp ((2 : ℝ)^M.T * (2*H+1)) - 1) * ∫⁻ x, f x ∂M.prior := by
  simp_rw [lintegral_survivorBirthMeasure _ _ _ hf]
  have h := lintegral_mono' (normalized_sum_birthLaw_le_prior M n J hH hJ) (le_refl f)
  simpa only [lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure] using h

/-- In particular the accumulated predictive second moment is finite for every
fixed prior-square-integrable Borel representative under the actual row law. -/
theorem lintegral_sum_survivorBirthMeasure_sq_lt_top (M : Model d) (n J : ℕ)
    {w : Point d → ℝ} (hw : Measurable w) (h₂ : MemLp w 2 M.prior) :
    ENNReal.ofReal (population n)⁻¹ *
        (∑ k ∈ Finset.range J, ∫⁻ ω, ∫⁻ x, ‖w x ^ 2‖ₑ ∂survivorBirthMeasure M.toSamplerData n k ω
          ∂runLaw M.toSamplerData n) < ∞ :=
  (lintegral_sum_survivorBirthMeasure_le_row M n J (f := fun x => ‖w x ^ 2‖ₑ) (hw.pow_const 2).enorm).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₂.integrable_sq.hasFiniteIntegral)

end NestedSampling
