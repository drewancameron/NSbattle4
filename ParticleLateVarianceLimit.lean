module

public import ParticleLateVariance
import ParticleG3Gaussian
import BirthVarianceSum
import all BorelBirthBracket

/-! # The terminal mass modulus and positive limiting evidence variance

The common birth interval contributes a response difference. Births
after the earlier horizon contribute their whole variance. Each term
is bounded by a constant times the change in terminal mass.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {s t H C : ℝ}

private def birthVar (t s : ℝ) :=
  testCov (fluidLiveMean M s) (evidenceResponse M s t) (evidenceResponse M s t)

private theorem response_bound (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, 0 ≤ u → ∀ x, |evidenceForcing M u x| ≤ C * r u)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable (evidenceResponse M s t) ∧ ∀ x, |evidenceResponse M s t x| ≤ (1 + C) * r s := by
  have he : totalCurve (.gaussian M) t M.likelihood s = evidenceResponse M s t :=
    totalCurve_gaussian M hst (EvidenceBounds.likelihood M)
  refine ⟨he ▸ measurable_totalCurve (.gaussian M) (EvidenceBounds.likelihood M).meas hs hst,?_⟩
  intro x
  have h1 := evidenceCorrection_bound M hC hb hs hst x
  have hr : 0 < r s := Real.exp_pos _
  have hr' : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hl : |r s * M.likelihood x| ≤ r s := by
    rw [abs_of_pos (mul_pos hr (M.likelihood_pos x))]
    exact mul_le_of_le_one_right hr.le (M.likelihood_le_one x)
  rw [← sub_add_cancel (evidenceResponse M s t x) (r s * M.likelihood x)]
  have hsq : r s ^ 2 ≤ r s := by
    rw [sq]
    exact mul_le_of_le_one_right hr.le hr'
  exact (abs_add_le _ _).trans ((add_le_add h1 hl).trans
    (by linarith only [mul_le_mul_of_nonneg_left hsq hC]))

private theorem birthVar_bound (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, 0 ≤ u → ∀ x, |evidenceForcing M u x| ≤ C * r u)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    |birthVar M t s| ≤ (1 + C)^2 * r s := by
  obtain ⟨hm,h⟩ := response_bound M hC hb hs hst
  have hv := fluidLiveVariance_bounds M (hs.trans hst) ⟨s,hs,hst⟩ hm h
  unfold birthVar
  rw [abs_of_nonneg hv.1]
  refine hv.2.trans ?_
  rw [mul_pow,sq (r s)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))) (sq_nonneg _)

private theorem birthVar_gap (hC : 0 ≤ C)
    (hb : ∀ u : ℝ, 0 ≤ u → ∀ x, |evidenceForcing M u x| ≤ C * r u)
    (hs : 0 ≤ s) (hst : s ≤ t) (htH : t ≤ H) :
    |birthVar M H s - birthVar M t s| ≤ 4 * (1 + C) * C * (r t - r H) * r s := by
  obtain ⟨hm,h⟩ := response_bound M hC hb hs hst
  obtain ⟨hm',h'⟩ := response_bound M hC hb hs (hst.trans htH)
  have hr : 0 < r s := Real.exp_pos _
  have hr' : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hd : 0 ≤ r t - r H := sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg htH))
  have he (x) : |evidenceResponse M s H x - evidenceResponse M s t x| ≤ C * (r t - r H) :=
    (evidenceResponse_tail M hb hs hst htH x).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hr') hd)
  exact (abs_fluidCov_sub_le M hs hm' hm' hm hm (by positivity) (by positivity)
    h' h' h h he he).trans_eq (by ring)

private theorem weighted_integral_le {f : ℝ → ℝ} (hst : s ≤ t)
    (hb : ∀ u ∈ Ioc s t, |f u| ≤ C * r u) :
    |∫ u in s..t, f u| ≤ C * (r s - r t) := by
  have he : (∫ u in s..t, r u) = r s - r t := by
    change (∫ u in s..t, Real.exp (-u)) = _
    rw [intervalIntegral.integral_comp_neg,integral_exp]
    rfl
  rw [← he,← intervalIntegral.integral_const_mul,← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le hst (ae_of_all _ hb)
    ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _)

private theorem birthVar_integrable (ht : 0 ≤ t) :
    IntervalIntegrable (birthVar M t) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
  have hi := integrableOn_evidenceResponse_birthCov M ht ht
  rw [min_self] at hi
  exact hi

private theorem variance_eq (ht : 0 ≤ t) :
    evidenceAsymptoticVariance M t = birthVar M t 0 + ∫ s in (0:ℝ)..t, birthVar M t s := by
  rw [intervalIntegral.integral_of_le ht,integral_Ioc_eq_integral_Ioo]
  have h0 : fluidLiveMean M 0 = fun h => ∫ x, h x ∂M.prior := by
    funext h
    simp [fluidLiveMean,r,cutTest,M.mass_lt_one]
  simp only [birthVar,h0,evidenceAsymptoticVariance]

/-- Lipschitz continuity in the terminal mass over all finite horizons. -/
theorem evidenceAsymptoticVariance_mass :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t H : ℝ, 0 ≤ t → t ≤ H →
      |evidenceAsymptoticVariance M H - evidenceAsymptoticVariance M t| ≤ K * (r t - r H) := by
  obtain ⟨C,hC,hb⟩ := evidenceForcing_decay M
  let D := 4 * (1 + C) * C
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D + D + (1+C)^2,by positivity,fun t H ht htH => ?_⟩
  have hH := ht.trans htH
  have hi := birthVar_integrable M hH
  have hi₁ : IntervalIntegrable (birthVar M H) volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht,uIcc_of_le hH]; exact Icc_subset_Icc_right htH)
  have hi₂ : IntervalIntegrable (birthVar M H) volume t H :=
    hi.mono_set (by rw [uIcc_of_le htH,uIcc_of_le hH]; exact Icc_subset_Icc_left ht)
  have h0 : r 0 = 1 := by simp [r]
  have ha := birthVar_gap M hC hb le_rfl ht htH
  rw [h0,mul_one] at ha
  have hc : |∫ u in (0:ℝ)..t, birthVar M H u - birthVar M t u| ≤ D * (r t - r H) := by
    have hd : 0 ≤ r t - r H := sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg htH))
    refine (weighted_integral_le (C := D * (r t - r H)) ht (fun u hu =>
      birthVar_gap M hC hb hu.1.le hu.2 htH)).trans (mul_le_of_le_one_right
        (mul_nonneg hD hd) ?_)
    rw [h0]
    exact sub_le_self _ (Real.exp_pos _).le
  have ht' := weighted_integral_le (f := birthVar M H) htH
    (fun u hu => birthVar_bound M hC hb (ht.trans hu.1.le) hu.2)
  rw [variance_eq M hH,variance_eq M ht,← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    ← add_assoc,add_sub_right_comm,add_sub_add_comm,
    ← intervalIntegral.integral_sub hi₁ (birthVar_integrable M ht)]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hc)) ht').trans_eq ?_)
  unfold D
  ring

/-- Population variance in the limit of vanishing terminal mass. -/
def lateVariance : ℝ := limUnder atTop (evidenceAsymptoticVariance M)

theorem evidenceAsymptoticVariance_tendsto :
    Tendsto (evidenceAsymptoticVariance M) atTop (𝓝 (lateVariance M)) := by
  obtain ⟨K,hK,h⟩ := evidenceAsymptoticVariance_mass M
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr (fun ε hε => ?_)
  have hlim : Tendsto (fun t => K * r t) atTop (𝓝 0) := by
    simpa only [mul_zero,r] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K
  obtain ⟨t,ht,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (hlim.eventually_lt_const hε)).exists
  refine ⟨t,fun H htH => ?_⟩
  rw [Real.dist_eq]
  exact (h t H ht htH).trans_lt ((mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.exp_pos _).le) hK).trans_lt he)

theorem lateVariance_pos : 0 < lateVariance M := by
  obtain ⟨v,hv,h⟩ := evidenceAsymptoticVariance_lower M
  exact hv.trans_le (ge_of_tendsto (evidenceAsymptoticVariance_tendsto M)
    ((eventually_ge_atTop (0:ℝ)).mono h))

/-- The deterministic variance error is at most a constant times the remaining mass. -/
theorem lateVariance_rate :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      |lateVariance M - evidenceAsymptoticVariance M t| ≤ K * r t := by
  obtain ⟨K,hK,h⟩ := evidenceAsymptoticVariance_mass M
  refine ⟨K,hK,fun t ht => le_of_tendsto
    (((evidenceAsymptoticVariance_tendsto M).sub_const (evidenceAsymptoticVariance M t)).abs) ?_⟩
  filter_upwards [eventually_ge_atTop t] with H htH
  exact (h t H ht htH).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hK)

end ParticleReview.Shrinking
