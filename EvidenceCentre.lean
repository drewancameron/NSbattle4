module

public import PriorMass

/-! # Deterministic evidence contributions and their strict crossing -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

theorem Model.likelihood_pos (M : Model d) (x : Point d) : 0 < M.likelihood x :=
  Real.exp_pos _

theorem Model.likelihood_le_one (M : Model d) (x : Point d) : M.likelihood x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith [M.V_nonneg x]) _))

theorem Model.integrable_likelihood (M : Model d) : Integrable M.likelihood M.prior :=
  (integrable_const (1 : ℝ)).mono' M.toSamplerData.likelihood_measurable.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_pos (M.likelihood_pos x)] using M.likelihood_le_one x)

private def below (M : Model d) (a : ℝ) := ∫ x in M.mass ⁻¹' Iio a, M.likelihood x ∂M.prior

private theorem remainder_eq_below (M : Model d) (t : ℝ) : remainderCentre M t = below M (r t) :=
  integral_indicator (M.measurable_mass measurableSet_Iio)

theorem deadCentre_add_remainderCentre (M : Model d) (t : ℝ) :
    deadCentre M t + remainderCentre M t = M.evidence := by
  rw [remainder_eq_below, add_comm]
  convert integral_add_compl (M.measurable_mass (measurableSet_Iio (a := r t))) M.integrable_likelihood using 2
  · rfl
  · rw [← preimage_compl, compl_Iio]
    rfl
  · rfl

theorem remainderCentre_zero (M : Model d) : remainderCentre M 0 = M.evidence := by
  simp [remainderCentre, r, cutTest, M.mass_lt_one, Model.evidence]

private theorem below_zero (M : Model d) : below M 0 = 0 := by
  have he : M.mass ⁻¹' Iio 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun _ => ENNReal.toReal_nonneg.not_gt
  simp [below, he]

private theorem below_sub (M : Model d) {a b : ℝ} (hab : a ≤ b) :
    below M b - below M a = ∫ x in M.mass ⁻¹' Ico a b, M.likelihood x ∂M.prior := by
  rw [below, below, ← setIntegral_sdiff (M.measurable_mass measurableSet_Iio)
    M.integrable_likelihood.integrableOn (preimage_mono (Iio_subset_Iio hab))]
  rw [← preimage_sdiff, Iio_sdiff_Iio]

private theorem below_sub_bounds (M : Model d) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ below M b - below M a ∧ below M b - below M a ≤ b - a := by
  rw [below_sub M hab]
  refine ⟨integral_nonneg (fun x => (M.likelihood_pos x).le), ?_⟩
  calc
    _ ≤ ∫ _ in M.mass ⁻¹' Ico a b, (1 : ℝ) ∂M.prior :=
      integral_mono M.integrable_likelihood.integrableOn (integrable_const _) M.likelihood_le_one
    _ = (volume.restrict (Ioo 0 1)).real (Ico a b) := by
      rw [setIntegral_one_eq_measureReal, ← M.map_mass, map_measureReal_apply M.measurable_mass measurableSet_Ico]
    _ ≤ volume.real (Ico a b) := ENNReal.toReal_mono (by simp [Real.volume_Ico]) (Measure.restrict_le_self _)
    _ = b - a := by simp [Real.volume_real_Ico, hab]

private theorem continuous_below (M : Model d) : Continuous (below M) := by
  suffices h : LipschitzWith 1 (below M) from h.continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  wlog hab : a ≤ b generalizing a b
  · simpa only [dist_comm] using this b a (le_of_not_ge hab)
  obtain ⟨hlo, hhi⟩ := below_sub_bounds M hab
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hlo)),
    abs_of_nonpos (sub_nonpos.mpr hab)]
  linarith

theorem continuous_remainderCentre (M : Model d) : Continuous (remainderCentre M) := by
  simp_rw [funext (remainder_eq_below M)]
  exact (continuous_below M).comp (Real.continuous_exp.comp continuous_neg)

theorem tendsto_remainderCentre (M : Model d) : Tendsto (remainderCentre M) atTop (𝓝 0) := by
  rw [← below_zero M]
  rw [funext (remainder_eq_below M)]
  exact
    ((continuous_below M).continuousAt (x := 0)).tendsto.comp Real.tendsto_exp_neg_atTop_nhds_zero

private theorem below_lt (M : Model d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    below M a < below M b := by
  rw [← sub_pos, below_sub M hab.le, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (M.likelihood_pos x).le) M.integrable_likelihood.integrableOn]
  have hs : Function.support M.likelihood = univ := eq_univ_of_forall fun x => (M.likelihood_pos x).ne'
  rw [hs, univ_inter, ← Measure.map_apply M.measurable_mass measurableSet_Ico, M.map_mass,
    restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (show Ico a b ⊆ Icc 0 1 from fun x hx => ⟨ha.trans hx.1, hx.2.le.trans hb⟩),
    Real.volume_Ico]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem strictAntiOn_remainderCentre (M : Model d) : StrictAntiOn (remainderCentre M) (Ici 0) := by
  intro s hs t _ hst
  rw [remainder_eq_below, remainder_eq_below]
  exact below_lt M (Real.exp_pos _).le (Real.exp_lt_exp.mpr (neg_lt_neg hst))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))

theorem remainderCentre_pos (M : Model d) {t : ℝ} (ht : 0 ≤ t) : 0 < remainderCentre M t := by
  rw [remainder_eq_below, ← below_zero M]
  exact below_lt M le_rfl (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))

/-- The unique positive time in the deterministic crossing clause of `StoppedEvidenceCLT`. -/
theorem exists_unique_evidenceCrossing (M : Model d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ remainderCentre M t = δ * deadCentre M t ∧
      ∀ s : ℝ, 0 < s → remainderCentre M s = δ * deadCentre M s → s = t := by
  let q := δ * M.evidence / (1 + δ)
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hden : 0 < 1 + δ := by linarith
  have hq : 0 < q := div_pos (mul_pos hδ hZ) hden
  have hqZ : q < M.evidence := (div_lt_iff₀ hden).mpr (by nlinarith)
  have heq (t : ℝ) : remainderCentre M t = δ * deadCentre M t ↔ remainderCentre M t = q := by
    have hd := deadCentre_add_remainderCentre M t
    rw [eq_div_iff hden.ne']
    constructor <;> intro h <;> nlinarith [congrArg (δ * ·) hd]
  obtain ⟨t, ht, h⟩ := isPreconnected_Ici.intermediate_value_Ioc (a := (0 : ℝ)) (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    (le_principal_iff.mpr (Ici_mem_atTop 0)) (continuous_remainderCentre M).continuousOn
    (tendsto_remainderCentre M) ⟨hq, by simpa [remainderCentre_zero] using hqZ.le⟩
  have htpos : 0 < t := lt_of_le_of_ne ht (fun he => by
    rw [← he, remainderCentre_zero] at h
    exact hqZ.ne h.symm)
  exact ⟨t, htpos, (heq t).mpr h, fun s hs hseq =>
    (strictAntiOn_remainderCentre M).injOn hs.le ht ((heq s).mp hseq |>.trans h.symm)⟩

/-- On the nonnegative time axis the strict stopping inequality holds exactly after
the deterministic crossing. At equality the strict test continues. -/
theorem remainderCentre_lt_mul_deadCentre_iff (M : Model d) {δ t s : ℝ}
    (hδ : 0 < δ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hcross : remainderCentre M t = δ * deadCentre M t) :
    remainderCentre M s < δ * deadCentre M s ↔ t < s := by
  have hR := (strictAntiOn_remainderCentre M).lt_iff_gt hs ht
  have hd := congrArg (δ * ·) ((deadCentre_add_remainderCentre M s).trans
    (deadCentre_add_remainderCentre M t).symm)
  have hgap : remainderCentre M s - δ * deadCentre M s =
      (1 + δ) * (remainderCentre M s - remainderCentre M t) := by
    nlinarith
  rw [← hR, ← sub_neg, hgap, ← mul_zero (1 + δ),
    mul_lt_mul_iff_right₀ (show 0 < 1 + δ by linarith), sub_neg]

end NestedSampling
