module

public import EvidenceWithinRunFixedToStop
public import EvidenceGridFitLimit
public import EvidenceResponseTimeMesh
public import EvidenceResponseHorizon
public import RecordTies

/-! # A consistent standard error from the original recorded run

At deterministic H, the grid correction is accurate on all positions that
occur through the last completed event. Start-time and terminal-time bounds
handle the two grid roundings in the empirical variance. The pathwise
terminal-index bound then transfers this one deterministic estimate to the
strict stop.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- Rounding a nonnegative clock to its last event costs at most one grid cell. -/
theorem completed_time_rounding (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (completed n s : ℝ)/population n ∈ Icc 0 s ∧
      s - (completed n s : ℝ)/population n ≤ 1/population n := by
  have hn : 0 < population n := by unfold population; positivity
  refine ⟨⟨by positivity,(div_le_iff₀ hn).mpr ?_⟩,?_⟩
  · rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hn.le hs)
  · rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne', mul_comm]
    exact (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one (population n*s)).le

private theorem recorded_cloud_bound (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) {s : ℝ} (hs : completed n s ≤ k) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x ∈ recordedSites M.toSamplerData n ω k, f x ≤ B) :
    liveMean M.toSamplerData n ω (completed n s) f ≤ B := by
  rw [liveMean, div_le_iff₀ (by positivity)]
  have hi (i : Label n) : f (live M.toSamplerData n ω (completed n s) i) ≤ B := by
    apply hb
    exact (union_subset_union (Subset.refl _) (image_mono (Iio_subset_Iio hs)))
      (live_mem_recordedSites M.toSamplerData n ω (completed n s) i)
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq (by simp [Label,mul_comm])

/-- A deterministic conversion from the correction error on recorded sites
to the full variance error. The tolerance also bounds the time mesh. -/
private theorem fitted_variance_error (M : Model d) {H η : ℝ} (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hmesh : 1/population n ≤ η)
    (hfit : ∀ j ≤ completed n H, ∀ x ∈ recordedSites M.toSamplerData n ω (completed n H),
      |empiricalGridCorrection M ω.1 (completed n H-j) j x -
        evidenceCorrection M ((j:ℝ)/population n) H x| ≤ η) :
    |withinRunEvidenceVariance M n (completed n H)
      (recordedEvidencePrefix M.toSamplerData n (completed n H) ω) -
      recordedOracleEvidenceVariance M H n ω| ≤
        (4*(1+H+Real.exp H)*(1+H)*(4+H) + 6*(1+H)^2) * η := by
  let k := completed n H
  let T := (k:ℝ)/population n
  let p := recordedEvidencePrefix M.toSamplerData n k ω
  let G := fun s => empiricalGridResponse M n k p (completed n s)
  have ht : T ∈ Icc 0 H := (completed_time_rounding n hH).1
  have hη : 0 ≤ η := le_trans (by unfold population; positivity) hmesh
  have hround : |T-H| ≤ η := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (completed_time_rounding n hH).2.trans hmesh
  have hG : Measurable (Function.uncurry G) := by
    have hm := measurable_prefixGridResponse (G := empiricalGridResponse M n k)
      (measurable_empiricalGridResponse M n k)
    have hf : Measurable (fun z : ℝ × Point d => ((p,z.1),z.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    convert hm.comp hf using 1
    funext z
    rfl
  let B := 1+H+Real.exp H
  have hB : 1+T ≤ B := (add_le_add le_rfl ht.2).trans (le_add_of_nonneg_right (Real.exp_pos H).le)
  have hb (s) (_hs : s ∈ Icc 0 T) (x) : |G s x| ≤ B :=
    (abs_empiricalGridResponse_le M n k p (completed n s) x).trans
      ((Real.exp_le_exp.mpr ht.2).trans (le_add_of_nonneg_left (by positivity)))
  let D := fun s => liveMean M.toSamplerData n ω (completed n s)
    (fun x => |G s x - evidenceResponse M s T x|)
  have hd (s) (hs : s ∈ Icc 0 T) : D s ≤ (4+H)*η := by
    let j := completed n s
    let u := (j:ℝ)/population n
    have hu : u ∈ Icc 0 s := (completed_time_rounding n hs.1).1
    have hj : j ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left (hs.2.trans ht.2)
      (by unfold population; positivity))
    refine recorded_cloud_bound M n ω k (s := s) hj (f := fun x => |G s x - evidenceResponse M s T x|)
      (fun x hx => ?_)
    have h₁ : |G s x - evidenceResponse M u H x| ≤ η := by
      have h := hfit j hj x hx
      rw [evidenceCorrection, sub_sub_eq_add_sub, add_comm (empiricalGridCorrection _ _ _ _ _)] at h
      exact h
    have h₂ : |evidenceResponse M u H x - evidenceResponse M s H x| ≤ (2+H)*η :=
      (abs_evidenceResponse_start_sub_le M hu.1 hu.2 (hs.2.trans ht.2) x).trans
        (mul_le_mul_of_nonneg_left ((completed_time_rounding n hs.1).2.trans hmesh) (by positivity))
    have h₃ : |evidenceResponse M s H x - evidenceResponse M s T x| ≤ η := by
      rw [abs_sub_comm]
      exact (abs_evidenceResponse_horizon_sub_le M hs.1 hs.2 (hs.2.trans ht.2) x).trans hround
    exact (abs_sub_le _ (evidenceResponse M u H x) _).trans
      ((add_le_add h₁ ((abs_sub_le _ (evidenceResponse M s H x) _).trans (add_le_add h₂ h₃))).trans_eq
        (by ring))
  have herr : recordedResponseError M T n ω G ≤ (1+H)*((4+H)*η) := by
    have hi : (∫ s in Ioo 0 T, D s) ≤ H*((4+H)*η) := by
      have hn (s) : 0 ≤ D s := by unfold D liveMean; positivity
      have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
      refine (integral_mono_of_nonneg (ae_of_all _ hn) (integrable_const ((4+H)*η)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hd s (Ioo_subset_Icc_self hs)
      · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left ht.1]
        exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
    exact (add_le_add (hd 0 ⟨le_rfl,ht.1⟩) hi).trans_eq (by ring)
  have h₁ := (recordedResponseVariance_sub_oracle_le M ht.1 hB n ω hG hb).trans
    (mul_le_mul_of_nonneg_left herr (by unfold B; positivity))
  have h₂ := (abs_recordedOracleEvidenceVariance_horizon_sub_le M ht ⟨hH,le_rfl⟩ n ω).trans
    (mul_le_mul_of_nonneg_left hround (by positivity))
  have heq : withinRunEvidenceVariance M n k p = recordedResponseVariance M T n ω G := by
    unfold withinRunEvidenceVariance p
    rw [prefixGridVariance_eq_recorded M ω]
    simp only [recordedResponseVariance, G, p, T, show completed n 0 = 0 by simp [completed]]
  exact (congrArg (fun y => |y - recordedOracleEvidenceVariance M H n ω|) heq).le.trans <|
    (abs_sub_le _ (recordedOracleEvidenceVariance M T n ω) _).trans
    ((add_le_add h₁ h₂).trans_eq (by unfold B; ring))

/-- The finite statistic computed on the original prefix through floor(NH)
consistently estimates the variance of the completed evidence fluctuation. -/
theorem withinRunEvidenceVariance_consistent (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) : WithinRunEvidenceVarianceConsistentAt M F H := by
  intro ε hε
  let C := 4*(1+H+Real.exp H)*(1+H)*(4+H) + 6*(1+H)^2
  have hc : 0 < C := by unfold C; positivity
  let η := (ε/2)/C
  have hη : 0 < η := div_pos (half_pos hε) hc
  have hcη : C*η = ε/2 := mul_div_cancel₀ _ hc.ne'
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hmesh := (Tendsto.const_div_atTop hN (1 : ℝ)).eventually (gt_mem_nhds hη)
  have hl := (empiricalGridCorrection_consistent M hH η hη).add
    (recordedOracleEvidenceVariance_consistent M F hH _ (half_pos hε))
  rw [add_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hmesh] with n hn
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hbad
  by_contra h
  have hfit : ∀ j ≤ completed n H, ∀ x ∈ recordedSites M.toSamplerData n ω (completed n H),
      |empiricalGridCorrection M ω.1 (completed n H-j) j x -
        evidenceCorrection M ((j:ℝ)/population n) H x| ≤ η :=
    fun j hj x hx => (lt_of_not_ge fun he => h (Or.inl ⟨j,hj,x,hx,he⟩)).le
  have ho : |recordedOracleEvidenceVariance M H n ω -
      limitCov M F H .evidence H .evidence| < ε/2 :=
    lt_of_not_ge fun he => h (Or.inr he)
  have hd := (fitted_variance_error M hH n ω hn.le hfit).trans_eq hcη
  exact (not_lt_of_ge hbad) ((abs_sub_le _ (recordedOracleEvidenceVariance M H n ω) _).trans_lt
    ((add_lt_add_of_le_of_lt hd ho).trans_eq (add_halves ε)))

/-- Variance consistency at the first strict hit on the unchanged physical row. -/
theorem withinRunStoppedVariance_consistent (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |recordedStopVariance M.toSamplerData δ (withinRunEvidenceVariance M) n ω -
        limitCov M F t .evidence t .evidence|}) atTop (𝓝 0) :=
  withinRunStoppedVariance_consistent_of_fixed M F hδ ht heq
    (withinRunEvidenceVariance_consistent M F ht.le) ε hε

/-- Studentization of the strictly stopped completed total by the standard
error computed from that run's position prefix, without auxiliary draws. -/
theorem withinRunReportedEvidence_pivot (M : Model d) (F : Tests M m l)
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) :=
  withinRunReportedEvidence_pivot_of_fixed M F hδ ht heq
    (withinRunEvidenceVariance_consistent M F ht.le)

/-- The strict-stop pivot only requires a positive threshold. The model
determines its unique positive crossing time. -/
theorem withinRunReportedEvidence_standardNormal (M : Model d) (F : Tests M m l)
    {δ : ℝ} (hδ : 0 < δ) :
    TendstoInDistribution (fun n ω => (stoppedTotal M hδ n ω - M.evidence) /
      withinRunReportedStandardError M δ n ω) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  obtain ⟨t, ht, heq, -⟩ := exists_unique_evidenceCrossing M hδ
  exact withinRunReportedEvidence_pivot M F hδ ht heq

end NestedSampling
