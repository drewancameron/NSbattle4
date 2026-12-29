module

public import ParticleLateStopClock
import all ParticlePlateauMedian

/-! # A median obstruction to an uncorrected Gaussian hitting time

The corrected fluctuation is centered Gaussian. If the physical cloud
rarely gets within e/√N of the peak, while the deterministic likelihood
mean is much closer, part of that Gaussian half-line is lost. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real NestedSampling
open scoped Topology NNReal
namespace ParticleReview.Shrinking

private theorem gaussian_left_loss {v : ℝ≥0} (hv : 0 < v) {Z : ℝ} (hZ : 0 < Z) :
    ∃ c : ℝ, 0 < c ∧ ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      (gaussianReal 0 v).real (Iic (-(Z*e/2))) ≤ 1/2 - 3*c*e := by
  let f := gaussianPDFReal 0 v
  have hp : 0 < f Z := gaussianPDFReal_pos _ _ _ hv.ne'
  refine ⟨f Z * Z / 6,by positivity,?_⟩
  intro e he he'
  let u := -(Z*e/2)
  have hu : u ≤ 0 := neg_nonpos.mpr (by positivity)
  have hf (x) (hx : x ∈ Ioc u 0) : f Z ≤ f x := by
    have hx' : |x| ≤ |Z| := by
      rw [abs_of_nonpos hx.2,abs_of_pos hZ]
      have hh := hx.1
      unfold u at hh
      linarith [mul_le_of_le_one_right hZ.le he']
    have hh := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rw [sq_abs,sq_abs] at hh
    simp only [f,gaussianPDFReal,sub_zero]
    gcongr
  have hl : f Z * (0-u) ≤ (gaussianReal 0 v).real (Ioc u 0) := by
    rw [measureReal_def,gaussianReal_apply_eq_integral _ hv.ne',
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]
    have h := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
      (measure_Ioc_lt_top (a := u) (b := (0:ℝ))).ne
      (f := f) (c := f Z) hf (integrable_gaussianPDFReal 0 v).integrableOn
    rwa [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hu)] at h
  rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr hu) measurableSet_Iic,
    gaussian_half hv] at hl
  change (gaussianReal 0 v).real (Iic u) ≤ _
  unfold u at *
  linarith only [hl]

private theorem stop_cdf {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {v : ℝ≥0}
    (h : TendstoInDistribution X atTop id μ (gaussianReal 0 v)) (u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun n => (μ n).real {ω | X n ω ≤ u}) atTop
      (𝓝 ((gaussianReal 0 v).real (Iic u))) := by
  have hb : ((gaussianReal 0 v).map id) (frontier (Iic u)) = 0 := by
    rw [Measure.map_id, frontier_Iic]
    by_cases hv : v = 0
    · simp [hv,hu.symm]
    have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
    exact measure_singleton _
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  change Tendsto (fun n => (μ n).map (X n) (Iic u)) atTop
    (𝓝 (((gaussianReal 0 v).map id) (Iic u))) at ht
  rw [Measure.map_id] at ht
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr
  intro n
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Iic]
  rfl

private theorem stop_mean_log {L m R e : ℝ} (hL : 0 < L) (hm : 0 < m) (hr : 0 < R)
    (he : 0 < e) (hl : e ≤ R * (1-L)) (hf : R * (1-m) ≤ e/4) :
    R * log (L/m) ≤ -e/2 := by
  have hm' : e * m ≤ 2 * R * (m-L) := by
    rcases le_total m 1 with hu|hu
    · linarith only [hl,hf,he,mul_le_of_le_one_right he.le hu]
    · have h : e ≤ R := by linarith only [hl,mul_pos hr hL]
      linarith only [hl,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu),
        mul_nonneg hr.le (sub_nonneg.mpr hu),he]
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hL hm)) hr.le).trans
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hm.ne',one_mul]
  linarith only [hm']

variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- The constant depends only on the fixed model. There is no independence
assumption between the observed live mean and the corrected time error. -/
theorem shrinking_time_median_margin :
    ∃ c : ℝ, 0 < c ∧ ∀ {δ t : ℕ → ℝ}, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
      ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      (∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
        sqrt (population n) * (1 - stopMean M δ n ω) < e} ≤ c * e) →
      (∀ᶠ n in atTop, sqrt (population n) * (1 - fluidLiveMean M (t n) M.likelihood) ≤ e/4) →
      ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
        sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ e/4} ≤
        1/2 - c*e := by
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hv := toNNReal_pos.mpr (lateVariance_pos M)
  obtain ⟨c,hc,h⟩ := gaussian_left_loss hv (half_pos hZ)
  refine ⟨c,hc,?_⟩
  intro δ t hδ hd ht e he he' hp hf
  have hclt := (shrinking_time_corrected_all M hδ hd ht).1
  have hlim := stop_cdf hclt (-(M.evidence/2*e/2)) (neg_ne_zero.mpr (by positivity))
  have hlt : (gaussianReal 0 (lateVariance M).toNNReal).real (Iic (-(M.evidence/2*e/2))) <
      1/2 - 2*c*e := (h he he').trans_lt (by linarith only [mul_pos hc he])
  filter_upwards [hp,hf,hlim.eventually_lt_const hlt] with n hn hfluid hcorr
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hcorr.le).trans (by linarith)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hmiss
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have hr : 0 < sqrt (population n) := by unfold population; positivity
  have hlog := stop_mean_log (stopMean_pos M δ n ω) hm hr he (le_of_not_gt hmiss) hfluid
  change sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ e/4 at hω
  change sqrt (population n) * M.evidence * (t n - firstHitTime M (δ n) n ω +
    log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)) ≤ -(M.evidence/2*e/2)
  linarith only [mul_le_mul_of_nonneg_left hω hZ.le,
    mul_le_mul_of_nonneg_left hlog hZ.le]

theorem shrinking_time_median :
    ∃ c : ℝ, 0 < c ∧ ∀ {δ t : ℕ → ℝ}, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
      ∀ {e : ℝ}, 0 < e → e ≤ 1 →
      (∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
        sqrt (population n) * (1 - stopMean M δ n ω) < e} ≤ c * e) →
      (∀ᶠ n in atTop, sqrt (population n) * (1 - fluidLiveMean M (t n) M.likelihood) ≤ e/4) →
      ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | t n ≤ firstHitTime M (δ n) n ω} ≤
        1/2 - c*e := by
  obtain ⟨c,hc,h⟩ := shrinking_time_median_margin M
  refine ⟨c,hc,?_⟩
  intro δ t hδ hd ht e he he' hp hf
  filter_upwards [h hδ hd ht he he' hp hf] with n hn
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  exact (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (sub_nonpos.mpr hω)).trans
    (by positivity)

/-- A deficit at a strictly positive threshold excludes all centered
Gaussian limits, including the point mass at zero. -/
theorem shrinking_time_margin_failure {c u Z : ℝ} (hc : 0 < c) (hu : 0 < u) (hZ : 0 < Z)
    (hm : ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} ≤ 1/2 - c) (v : ℝ≥0) :
    ¬ TendstoInDistribution
      (fun n ω => sqrt (population n) * Z * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v) := by
  intro h
  have hlim := stop_cdf h (Z*u) (mul_pos hZ hu).ne'
  have hl : 1/2 ≤ (gaussianReal 0 v).real (Iic (Z*u)) := by
    by_cases hv : v = 0
    · simp [hv,measureReal_def,(mul_pos hZ hu).le]
      norm_num
    rw [← gaussian_half (pos_of_ne_zero hv)]
    exact measureReal_mono (Iic_subset_Iic.mpr (mul_pos hZ hu).le)
  refine (show (1:ℝ)/2 - c < 1/2 by linarith).not_ge (hl.trans (le_of_tendsto hlim ?_))
  filter_upwards [hm] with n hn
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  change sqrt (population n) * Z * (t n - firstHitTime M (δ n) n ω) ≤ Z*u at hω
  rw [mul_comm _ Z,mul_assoc] at hω
  exact le_of_mul_le_mul_left hω hZ

theorem shrinking_time_not_gaussian {c : ℝ} {v : ℝ≥0}
    (hm : ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      t n ≤ firstHitTime M (δ n) n ω} ≤ 1/2 - c) (hc : 0 < c) (hv : 0 < v) :
    ¬ TendstoInDistribution (fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 v) := by
  intro h
  have hlim := half_of_gaussian_limit h hv
  refine (show (1:ℝ)/2 - c < 1/2 by linarith).not_ge (le_of_tendsto hlim ?_)
  filter_upwards [hm] with n hn
  have hp : 0 < sqrt (population n) := by unfold population; positivity
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hω hp)

end ParticleReview.Shrinking
