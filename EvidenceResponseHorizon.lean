module

public import EvidenceRecordedResponse

/-! # Terminal-horizon stability of the evidence response

The forcing in C1 (40) is independent of the terminal horizon when the
fitted mass curve is held fixed. On the recorded clouds this controls the
change of test in G5.61 over the common interval. The remaining birth times
contribute at most their interval length times a uniform variance bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ} {s H K U : ℝ}

private theorem bounded_integrable_time {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ u ∈ Ioo s H, |f u| ≤ B) : IntegrableOn f (Ioo s H) :=
  IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hf.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioo).mono hb)

private theorem integral_horizon_sub_le {f : ℝ → ℝ} {B : ℝ} (hsK : s ≤ K) (hKH : K ≤ H)
    (hf : Measurable f) (hb : ∀ u ∈ Ioo s H, |f u| ≤ B) :
    |(∫ u in Ioo s H, f u) - ∫ u in Ioo s K, f u| ≤ B * |H-K| := by
  have hi := bounded_integrable_time hf hb
  have hiH := (intervalIntegrable_iff_integrableOn_Ioo_of_le (hsK.trans hKH)).mpr hi
  have hiK := (intervalIntegrable_iff_integrableOn_Ioo_of_le hsK).mpr
    (hi.mono_set (Ioo_subset_Ioo_right hKH))
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hsK.trans hKH), ← intervalIntegral.integral_of_le hsK,
    intervalIntegral.integral_interval_sub_left hiH hiK, intervalIntegral.integral_of_le hKH,
    integral_Ioc_eq_integral_Ioo, abs_of_nonneg (sub_nonneg.mpr hKH)]
  exact (norm_setIntegral_le_of_norm_le_const (μ := volume) (f := f) (s := Ioo K H)
    (by simp [Real.volume_Ioo]) (fun u hu => hb u ⟨hsK.trans_lt hu.1,hu.2⟩)).trans_eq
      (by rw [Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr hKH)])

private theorem curve_bound_ordered (M : Model d) {a : ℝ → ℝ} (ha : Measurable a)
    (hs : 0 ≤ s) (hsK : s ≤ K) (hKH : K ≤ H) (x : Point d) :
    |curveEvidenceResponse M a s H x - curveEvidenceResponse M a s K x| ≤ |H-K| := by
  have hm : Measurable (fun u => weightedCurveForcing M a s u x) :=
    measurable_weightedCurveForcing M (a := fun _ => a) (ha.comp measurable_snd)
      measurable_const measurable_id measurable_const
  have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rw [curveEvidenceResponse, curveEvidenceResponse, add_sub_add_left_eq_sub]
  exact (integral_horizon_sub_le hsK hKH hm
    (fun u hu => (abs_weightedCurveForcing_le M a hu.1.le x).trans hr)).trans_eq (one_mul _)

/-- Unit Lipschitz constant in the terminal time, including for a fixed
empirical mass curve with jumps. -/
theorem abs_curveEvidenceResponse_horizon_sub_le (M : Model d) {a : ℝ → ℝ} (ha : Measurable a)
    (hs : 0 ≤ s) (hsH : s ≤ H) (hsK : s ≤ K) (x : Point d) :
    |curveEvidenceResponse M a s H x - curveEvidenceResponse M a s K x| ≤ |H-K| := by
  rcases le_total K H with h|h
  · exact curve_bound_ordered M ha hs hsK h x
  · rw [abs_sub_comm, abs_sub_comm H K]
    exact curve_bound_ordered M ha hs hsH h x

theorem abs_evidenceResponse_horizon_sub_le (M : Model d)
    (hs : 0 ≤ s) (hsH : s ≤ H) (hsK : s ≤ K) (x : Point d) :
    |evidenceResponse M s H x - evidenceResponse M s K x| ≤ |H-K| := by
  rw [← curveEvidenceResponse_r M hs hsH, ← curveEvidenceResponse_r M hs hsK]
  exact abs_curveEvidenceResponse_horizon_sub_le M
    (Real.measurable_exp.comp measurable_id.neg) hs hsH hsK x

private theorem measurable_variance_time (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {F : ℝ → Point d → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun s => recordedLiveVariance M n ω s (F s)) := by
  have h := (measurable_recordedLiveVariance_family M n hF).comp
    (measurable_id.prodMk (measurable_const (a := ω)))
  simpa only [Function.comp_def, id_eq] using h

private theorem recorded_curve_ordered (M : Model d) {a : ℝ → ℝ} (ha : Measurable a)
    (hK : 0 ≤ K) (hKH : K ≤ H) (hU : H ≤ U) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |recordedResponseVariance M H n ω (fun s => curveEvidenceResponse M a s H) -
     recordedResponseVariance M K n ω (fun s => curveEvidenceResponse M a s K)| ≤
      6 * (1+U)^2 * |H-K| := by
  let B := 1 + U
  have hB : 0 ≤ B := by dsimp [B]; linarith
  let F := fun (T s : ℝ) => curveEvidenceResponse M a s T
  let V := fun T s => recordedLiveVariance M n ω s (F T s)
  have hm (T : ℝ) : Measurable (V T) := by
    have hF : Measurable (Function.uncurry (F T)) :=
      measurable_curveEvidenceResponse_param M (a := fun _ => a) (ha.comp measurable_snd)
        measurable_fst measurable_const measurable_snd
    exact measurable_variance_time M n ω hF
  have hb {T s : ℝ} (ht : T ≤ U) (hs : 0 ≤ s) (hst : s ≤ T) (x : Point d) : |F T s x| ≤ B :=
    (abs_curveEvidenceResponse_le M hs hst x).trans (add_le_add le_rfl ht)
  have hV {T s : ℝ} (ht : T ≤ U) (hs : 0 ≤ s) (hst : s ≤ T) : |V T s| ≤ 2 * B^2 := by
    have hf := hb ht hs hst
    unfold V recordedLiveVariance testCov
    rw [two_mul, sq]
    refine (abs_sub ..).trans (add_le_add (abs_recordedLiveMean_le M n ω s (fun x => ?_)) ?_)
    · rw [abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (hf x)
    · rw [abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (abs_recordedLiveMean_le M n ω s hf)
  have hd (s : ℝ) (hs : s ∈ Icc 0 K) : |V H s - V K s| ≤ 4 * B * |H-K| := by
    refine (abs_recordedLiveVariance_sub_le M n ω s (hb hU hs.1 (hs.2.trans hKH))
      (hb (hKH.trans hU) hs.1 hs.2)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (le_abs_self _).trans (abs_recordedLiveMean_le M n ω s ?_)
    intro x
    rw [abs_abs]
    exact curve_bound_ordered M ha hs.1 hs.2 hKH x
  have hiH := bounded_integrable_time (s := 0) (H := K) (hm H)
    (fun u hu => hV hU hu.1.le (hu.2.le.trans hKH))
  have hiK := bounded_integrable_time (s := 0) (H := K) (hm K)
    (fun u hu => hV (hKH.trans hU) hu.1.le hu.2.le)
  have common : |(∫ s in Ioo 0 K, V H s) - ∫ s in Ioo 0 K, V K s| ≤ 4 * B * |H-K| * U := by
    rw [← integral_sub hiH hiK]
    refine (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 K)
      (f := fun s => V H s - V K s) (by simp [Real.volume_Ioo])
      (fun s hs => hd s (Ioo_subset_Icc_self hs))).trans ?_
    rw [Real.volume_real_Ioo,sub_zero,max_eq_left hK]
    exact mul_le_mul_of_nonneg_left (hKH.trans hU) (by positivity)
  have tail := integral_horizon_sub_le hK hKH (hm H) (fun s hs => hV hU hs.1.le hs.2.le)
  change |(V H 0 + ∫ s in Ioo 0 H, V H s) - (V K 0 + ∫ s in Ioo 0 K, V K s)| ≤ _
  rw [add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (hd 0 ⟨le_rfl,hK⟩)
    ((abs_sub_le _ (∫ s in Ioo 0 K, V H s) _).trans (add_le_add tail common))).trans_eq ?_)
  dsimp [B]
  ring

/-- Uniform in every row and every realization, provided the mass curve is
the same at the two terminal horizons. -/
theorem recordedCurveVariance_horizon_sub_le (M : Model d) {a : ℝ → ℝ} (ha : Measurable a)
    (hH : H ∈ Icc 0 U) (hK : K ∈ Icc 0 U) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |recordedResponseVariance M H n ω (fun s => curveEvidenceResponse M a s H) -
     recordedResponseVariance M K n ω (fun s => curveEvidenceResponse M a s K)| ≤
      6 * (1+U)^2 * |H-K| := by
  rcases le_total K H with h|h
  · exact recorded_curve_ordered M ha hK.1 h hH.2 n ω
  · rw [abs_sub_comm, abs_sub_comm H K]
    exact recorded_curve_ordered M ha hH.1 h hK.2 n ω

private theorem oracle_eq_recorded_curve (M : Model d) (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    recordedOracleEvidenceVariance M H n ω =
      recordedResponseVariance M H n ω (fun s => curveEvidenceResponse M r s H) := by
  simp only [recordedOracleEvidenceVariance, recordedResponseVariance, recordedBirthVariance]
  rw [curveEvidenceResponse_r M le_rfl hH]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => by
    rw [curveEvidenceResponse_r M hs.1.le hs.2.le]

theorem abs_recordedOracleEvidenceVariance_horizon_sub_le (M : Model d)
    (hH : H ∈ Icc 0 U) (hK : K ∈ Icc 0 U) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |recordedOracleEvidenceVariance M H n ω - recordedOracleEvidenceVariance M K n ω| ≤
      6 * (1+U)^2 * |H-K| := by
  rw [oracle_eq_recorded_curve M hH.1, oracle_eq_recorded_curve M hK.1]
  exact recordedCurveVariance_horizon_sub_le M
    (Real.measurable_exp.comp measurable_id.neg) hH hK n ω

/-- Compact-horizon control of the analytical oracle, pathwise even at a
randomly selected terminal time inside the interval. -/
theorem recordedOracleEvidenceVariance_horizon_bound (M : Model d) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (u v : ℝ),
      u ∈ Icc 0 U → v ∈ Icc 0 U →
      |recordedOracleEvidenceVariance M u n ω - recordedOracleEvidenceVariance M v n ω| ≤
        C * |u-v| :=
  ⟨6 * (1+U)^2, mul_nonneg (by norm_num) (pow_nonneg (add_nonneg zero_le_one hU) _), fun n ω _ _ hu hv =>
    abs_recordedOracleEvidenceVariance_horizon_sub_le M hu hv n ω⟩

end NestedSampling
