module

public import EvidenceRecordedLiveVariance

/-! # Integrated birth variance on a recorded run

For a deterministic bounded Borel test family we average the empirical
variances of the post-replacement live clouds over time. The bound is
integrated in time, with no supremum over a changing test. Use of the
exact G5.61 response below is an analytical intermediate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- Recorded live variances integrated up to a deterministic horizon. -/
def recordedBirthVariance (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (H : ℝ) (F : ℝ → Point d → ℝ) : ℝ :=
  ∫ s in Ioo 0 H, recordedLiveVariance M n ω s (F s)

private theorem live_family_measurable (M : Model d) (n : ℕ)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × Noise M.toSamplerData n =>
      liveMean M.toSamplerData n p.2 (completed n p.1) (F p.1)) := by
  have hk : Measurable (fun p : ℝ × Noise M.toSamplerData n => completed n p.1) :=
    (measurable_const.mul measurable_fst).nat_floor
  have hl : Measurable (fun p : Noise M.toSamplerData n × ℕ =>
      live M.toSamplerData n p.1 p.2) :=
    measurable_from_prod_countable_left (fun k => measurable_live M.toSamplerData n k)
  unfold liveMean
  apply Measurable.div_const
  apply Finset.measurable_fun_sum
  intro i _
  exact hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
    (hl.comp (measurable_snd.prodMk hk))))

theorem measurable_recordedLiveVariance_family (M : Model d) (n : ℕ)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : ℝ × Noise M.toSamplerData n =>
      recordedLiveVariance M n p.2 p.1 (F p.1)) := by
  have h := live_family_measurable M n hF
  exact (live_family_measurable M n (F := fun s x => F s x * F s x)
    (hF.mul hF)).sub (h.mul h)

theorem measurable_recordedBirthVariance (M : Model d) (n : ℕ) (H : ℝ)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun ω => recordedBirthVariance M n ω H F) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 H)) := ⟨by simp [Real.volume_Ioo]⟩
  exact ((measurable_recordedLiveVariance_family M n hF).stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioo 0 H))).measurable

private theorem fluid_variance_measurable (M : Model d)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun s => testCov (fluidLiveMean M s) (F s) (F s)) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have h := measurable_massCutMean M hr hF
  exact (measurable_massCutMean M hr (F := fun s x => F s x * F s x)
    (hF.mul hF)).sub (h.mul h)

private theorem var_bound {A : (Point d → ℝ) → ℝ}
    (hA : ∀ {g : Point d → ℝ} {C : ℝ}, (∀ x, |g x| ≤ C) → |A g| ≤ C)
    {f : Point d → ℝ} {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |testCov A f f| ≤ B*B + B*B := by
  apply (abs_sub ..).trans
  apply add_le_add (hA (fun x => ?_))
  · rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (hA hf)
  · rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (hf x)

/-- A common L¹ rate for all deterministic jointly Borel families with one
envelope. Tests may depend on time and row. They are fixed independently
of the observed cloud. -/
theorem recordedBirthVariance_bound (M : Model d) {H : ℝ} (hH : 0 ≤ H) (B : ℝ) :
    ∃ C : ℝ, ∀ {F : ℝ → Point d → ℝ}, Measurable (Function.uncurry F) →
      (∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) → ∀ n,
      let v := ∫ s in Ioo 0 H, testCov (fluidLiveMean M s) (F s) (F s)
      let D := fun ω => |recordedBirthVariance M n ω H F - v|
      Integrable D (runLaw M.toSamplerData n) ∧
      (∫ ω, D ω ∂runLaw M.toSamplerData n) ≤ C / Real.sqrt (population n) := by
  obtain ⟨C,hC⟩ := recordedLiveVariance_envelope M hH B
  refine ⟨H*C,?_⟩
  intro F hF hb n v D
  let μ := runLaw M.toSamplerData n
  let ν := volume.restrict (Ioo 0 H)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  let V := fun s => testCov (fluidLiveMean M s) (F s) (F s)
  let Y := fun s ω => recordedLiveVariance M n ω s (F s)
  let G := fun s ω => Y s ω - V s
  let K := B*B + B*B
  have hm : Measurable (Function.uncurry Y) := measurable_recordedLiveVariance_family M n hF
  have hv : Measurable V := fluid_variance_measurable M hF
  have hn : Measurable (Function.uncurry G) := hm.sub (hv.comp measurable_fst)
  have hY (s) (hs : s ∈ Ioo 0 H) (ω) : |Y s ω| ≤ K :=
    var_bound (fun h => abs_recordedLiveMean_le M n ω s h) (hb s hs)
  have hV (s) (hs : s ∈ Ioo 0 H) : |V s| ≤ K :=
    var_bound (fun h => abs_massCutMean_le M (a := r s)
      ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩ h) (hb s hs)
  have hi : Integrable (Function.uncurry G) (ν.prod μ) := by
    apply Integrable.of_bound hn.aestronglyMeasurable (K+K)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ s ∂ν, s ∈ Ioo 0 H from ae_restrict_mem measurableSet_Ioo)] with p hp
    exact (abs_sub ..).trans (add_le_add (hY _ hp p.2) (hV _ hp))
  have hv' : Integrable V ν := .of_bound hv.aestronglyMeasurable K
    ((ae_restrict_mem measurableSet_Ioo).mono hV)
  have he (ω) : ‖D ω‖ ≤ ∫ s, ‖G s ω‖ ∂ν := by
    have hy : Integrable (fun s => Y s ω) ν := .of_bound
      (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
      ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs => hY s hs ω))
    change ‖|(∫ s, Y s ω ∂ν) - ∫ s, V s ∂ν|‖ ≤ _
    rw [Real.norm_eq_abs, abs_abs, ← integral_sub hy hv']
    exact norm_integral_le_integral_norm (μ := ν) (fun s => G s ω)
  have hd : Integrable D μ := hi.norm.integral_prod_right.mono'
    (continuous_abs.measurable.comp ((measurable_recordedBirthVariance M n H hF).sub_const v)).aestronglyMeasurable
    (ae_of_all _ he)
  refine ⟨hd,?_⟩
  calc
    _ ≤ ∫ ω, ∫ s, ‖G s ω‖ ∂ν ∂μ :=
      integral_mono hd hi.norm.integral_prod_right (fun ω => (le_abs_self _).trans (he ω))
    _ = ∫ s, ∫ ω, ‖G s ω‖ ∂μ ∂ν := (integral_integral_swap hi.norm).symm
    _ ≤ ∫ _s, C / Real.sqrt (population n) ∂ν := by
      apply integral_mono_ae hi.norm.integral_prod_left (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hf : Measurable (F s) := hF.comp (measurable_const.prodMk measurable_id)
      obtain ⟨Z,hz,hl,he'⟩ := hC hf (hb s hs) n
      exact (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        hz (ae_of_all _ fun ω => he' ω s (Ioo_subset_Icc_self hs))).trans hl
    _ = _ := by
      rw [integral_const, smul_eq_mul, show ν.real univ = H by
        simp [ν,measureReal_def,Real.volume_Ioo, ENNReal.toReal_ofReal hH], mul_div_assoc]

theorem recordedBirthVariance_consistent (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    {B : ℝ} (hb : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |recordedBirthVariance M n ω H F -
      ∫ s in Ioo 0 H, testCov (fluidLiveMean M s) (F s) (F s)|}) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := recordedBirthVariance_bound M hH B
  have h : Tendsto (fun n => C / Real.sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)) _
  have h' := h.div_const ε
  rw [zero_div] at h'
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => ENNReal.toReal_nonneg)
  intro n
  obtain ⟨hi,he⟩ := hC hF hb n
  exact (le_div_iff₀' hε).mpr ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hi ε).trans he)

/-- Analytical intermediate for G5.61. All cloud averages use the same
observed run. Evaluating the exact response still requires population
integrals. A feasible estimate needs a fitted response.  -/
def recordedOracleEvidenceVariance (M : Model d) (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  recordedLiveVariance M n ω 0 (evidenceResponse M 0 H) +
    recordedBirthVariance M n ω H (fun s => evidenceResponse M s H)

private def oracleFamily (M : Model d) (H s : ℝ) :=
  evidenceResponse M (max 0 (min s H)) H

private theorem oracleFamily_bb (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    EvidenceBounds.BB (Function.uncurry (oracleFamily M H)) :=
  boundedBorel_evidenceResponse M (s := fun s : ℝ => max 0 (min s H))
    (measurable_const.max (measurable_id.min measurable_const))
    (fun _ => le_max_left ..) (fun s => max_le hH (min_le_right s H))

private theorem oracleFamily_eq (M : Model d) {s H : ℝ} (hs : s ∈ Icc 0 H) :
    oracleFamily M H s = evidenceResponse M s H := by
  simp only [oracleFamily, min_eq_left hs.2, max_eq_right hs.1]

private theorem recordedOracle_eq (M : Model d) {H : ℝ} (hH : 0 ≤ H) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    recordedOracleEvidenceVariance M H n ω =
      recordedLiveVariance M n ω 0 (oracleFamily M H 0) +
        recordedBirthVariance M n ω H (oracleFamily M H) := by
  rw [recordedOracleEvidenceVariance, oracleFamily_eq M (show (0:ℝ) ∈ Icc 0 H from ⟨le_rfl,hH⟩)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [oracleFamily_eq M (Ioo_subset_Icc_self hs)]

theorem measurable_recordedOracleEvidenceVariance (M : Model d) {H : ℝ} (hH : 0 ≤ H) (n : ℕ) :
    Measurable (recordedOracleEvidenceVariance M H n) := by
  have hm := (oracleFamily_bb M hH).meas
  have h0 : Measurable (oracleFamily M H 0) := hm.comp (measurable_const.prodMk measurable_id)
  have h := measurable_liveMean M.toSamplerData n (completed n 0) h0
  rw [funext (recordedOracle_eq M hH n)]
  exact ((measurable_liveMean M.toSamplerData n _ (h0.mul h0)).sub (h.mul h)).add
    (measurable_recordedBirthVariance M n H hm)

private theorem oracle_target {m l : ℕ} (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) :
    limitCov M F H .evidence H .evidence =
      testCov (fluidLiveMean M 0) (oracleFamily M H 0) (oracleFamily M H 0) +
      ∫ s in Ioo 0 H, testCov (fluidLiveMean M s) (oracleFamily M H s) (oracleFamily M H s) := by
  have he : fluidLiveMean M 0 = fun f => ∫ x, f x ∂M.prior := by
    funext f
    rw [← massCutMean_r, show r 0 = 1 by simp [r], massCutMean_one]
  rw [limitCov_evidence_eq_response M F hH hH, min_self, he,
    oracleFamily_eq M (show (0:ℝ) ∈ Icc 0 H from ⟨le_rfl,hH⟩)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  simp only [oracleFamily_eq M (Ioo_subset_Icc_self hs)]

/-- G5.61 with the initial and birth variances evaluated on one recorded
run. The exact deterministic response is used in both terms. Consistency
holds with arbitrary dependence between the two estimates. -/
theorem recordedOracleEvidenceVariance_consistent {m l : ℕ} (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |recordedOracleEvidenceVariance M H n ω -
      limitCov M F H .evidence H .evidence|}) atTop (𝓝 0) := by
  obtain ⟨hm,B,hB⟩ := oracleFamily_bb M hH
  have h0 : Measurable (oracleFamily M H 0) := hm.comp (measurable_const.prodMk measurable_id)
  have hinit := recordedLiveVariance_uniform_lln M hH h0 (fun x => hB (0,x)) (half_pos hε)
  have hbirth := recordedBirthVariance_consistent M hH hm
    (fun s _ x => hB (s,x)) (half_pos hε)
  have h := hinit.add hbirth
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, recordedOracle_eq M hH, oracle_target M F hH] at hω
  rw [add_sub_add_comm] at hω
  by_contra hbad
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_le] at hbad
  have hzero := hbad.1 0
  have hi := lt_of_not_ge (fun hi => hzero ⟨⟨le_rfl,hH⟩,hi⟩)
  exact (lt_irrefl ε) ((hω.trans (abs_add_le ..)).trans_lt
    ((add_lt_add hi hbad.2).trans_eq (add_halves ε)))

end NestedSampling
