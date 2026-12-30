module

public import ParticlePayoff

/-! # A strict fluid crossing for a payoff with structural zeros

The positive region agrees almost surely with an initial interval of
ranks. The gap can be constant while the live cut contains this interval.
Thereafter each strip removed from the positive region has positive
integral, even without a uniform lower bound on the payoff. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview

variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {B α δ : ℝ}

def zeroGapCentre (f : Point d → ℝ) (δ s : ℝ) : ℝ :=
  (1 + δ) * (r s * fluidLiveMean M s f) - δ * (∫ x, f x ∂M.prior)

private theorem zeroGap_integrable (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Integrable f M.prior :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)

private theorem zeroGap_remainder (f : Point d → ℝ) (s : ℝ) :
    r s * fluidLiveMean M s f = ∫ x in M.mass ⁻¹' Iio (r s), f x ∂M.prior := by
  rw [fluidLiveMean, mul_div_cancel₀ _ (show r s ≠ 0 from (Real.exp_pos _).ne')]
  exact integral_indicator (M.measurable_mass measurableSet_Iio)

/-- Nonnegative payoffs give a nonincreasing gap, regardless of support. -/
theorem zeroGap_antitone (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ x, |f x| ≤ B) (hδ : 0 < δ) :
    AntitoneOn (zeroGapCentre M f δ) (Ici 0) := by
  intro s _ t _ hst
  have h : r t ≤ r s := Real.exp_le_exp.mpr (neg_le_neg hst)
  rw [zeroGapCentre, zeroGapCentre, zeroGap_remainder, zeroGap_remainder]
  rw [sub_le_sub_iff_right]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (zeroGap_integrable M hf hb).integrableOn (ae_of_all _ h0)
      (ae_of_all _ fun _ hx => lt_of_lt_of_le hx h)) (by positivity)

private theorem zeroGap_strip {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < M.prior (M.mass ⁻¹' Ico a b) := by
  rw [← Measure.map_apply M.measurable_mass measurableSet_Ico, M.map_mass,
    restrict_Ioo_eq_restrict_Icc, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (show Ico a b ⊆ Icc 0 1 from fun _ hx =>
      ⟨ha.trans hx.1, hx.2.le.trans hb⟩), Real.volume_Ico]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem zeroGap_mean_pos (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ x, |f x| ≤ B) (ha : 0 < α) (ha1 : α ≤ 1)
    (hsupport : ∀ᵐ x ∂M.prior, 0 < f x ↔ M.mass x < α) :
    0 < ∫ x, f x ∂M.prior := by
  rw [integral_pos_iff_support_of_nonneg h0 (zeroGap_integrable M hf hb)]
  apply (zeroGap_strip M le_rfl ha ha1).trans_le
  apply measure_mono_ae
  filter_upwards [hsupport] with x hx
  exact fun h => (hx.mpr h.2).ne'

private theorem zeroGap_strict (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ x, |f x| ≤ B) (ha1 : α ≤ 1)
    (hsupport : ∀ᵐ x ∂M.prior, 0 < f x ↔ M.mass x < α)
    (hδ : 0 < δ) {s t : ℝ} (hst : s < t) (ha : r t < α) :
    zeroGapCentre M f δ t < zeroGapCentre M f δ s := by
  have h : r t < r s := Real.exp_lt_exp.mpr (neg_lt_neg hst)
  simp only [zeroGapCentre, sub_lt_sub_iff_right]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hi := zeroGap_integrable M hf hb
  rw [← sub_pos, zeroGap_remainder M f s, zeroGap_remainder M f t,
    ← setIntegral_sdiff (M.measurable_mass measurableSet_Iio) hi.integrableOn
      (preimage_mono (Iio_subset_Iio h.le)), ← preimage_sdiff, Iio_sdiff_Iio,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ h0) hi.integrableOn]
  apply (zeroGap_strip M (Real.exp_pos _).le (lt_min h ha)
    ((min_le_right _ _).trans ha1)).trans_le
  apply measure_mono_ae
  filter_upwards [hsupport] with x hx
  intro hx'
  exact ⟨(hx.mpr (lt_min_iff.mp hx'.2).2).ne', hx'.1, (lt_min_iff.mp hx'.2).1⟩

private theorem zeroGap_before (h0 : ∀ x, 0 ≤ f x)
    (hsupport : ∀ᵐ x ∂M.prior, 0 < f x ↔ M.mass x < α)
    (δ : ℝ) {t : ℝ} (ht : α ≤ r t) :
    zeroGapCentre M f δ t = ∫ x, f x ∂M.prior := by
  have he : cutTest M (r t) f =ᵐ[M.prior] f := by
    filter_upwards [hsupport] with x hx
    rw [cutTest]
    split_ifs with h
    · rfl
    · exact le_antisymm (h0 x) (not_lt.mp fun hp => h ((hx.mp hp).trans_le ht))
  rw [zeroGapCentre, fluidLiveMean, mul_div_cancel₀ _ (show r t ≠ 0 from (Real.exp_pos _).ne'),
    integral_congr_ae he]
  ring

/-- The gap is strictly positive before the crossing and strictly
negative afterwards. The initial interval of zero-payoff deletions can
have positive length, including when the payoff is discontinuous. -/
theorem zeroGap_crossing (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hb : ∀ x, |f x| ≤ B) (ha : 0 < α) (ha1 : α ≤ 1)
    (hsupport : ∀ᵐ x ∂M.prior, 0 < f x ↔ M.mass x < α) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ zeroGapCentre M f δ t = 0 ∧
      (∀ s : ℝ, 0 ≤ s → s < t → 0 < zeroGapCentre M f δ s) ∧
      (∀ s : ℝ, t < s → zeroGapCentre M f δ s < 0) := by
  have hm := zeroGap_mean_pos M hf h0 hb ha ha1 hsupport
  have hstart : 0 < zeroGapCentre M f δ 0 :=
    (zeroGap_before M h0 hsupport δ (show α ≤ r 0 by simpa [r] using ha1)).symm ▸ hm
  have hc : Continuous (zeroGapCentre M f δ) :=
    (continuous_const.mul ((show Continuous r from Real.continuous_exp.comp continuous_neg).mul
      (continuous_fluidLiveMean_borel M hf hb))).sub continuous_const
  have hr : Tendsto (fun s => r s * fluidLiveMean M s f) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun s => r s * B) atTop (𝓝 0) by
      simpa [r] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < r s from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_fluidLiveMean M hs hb) (Real.exp_pos _).le
  have hl : Tendsto (zeroGapCentre M f δ) atTop (𝓝 (-(δ * ∫ x, f x ∂M.prior))) := by
    unfold zeroGapCentre
    simpa using (hr.const_mul (1 + δ)).sub_const (δ * ∫ x, f x ∂M.prior)
  obtain ⟨t, ht, heq⟩ := isPreconnected_Ici.intermediate_value_Ioc (a := (0 : ℝ))
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) (le_principal_iff.mpr (Ici_mem_atTop 0))
    hc.continuousOn hl ⟨neg_neg_of_pos (mul_pos hδ hm), hstart.le⟩
  have hpos : 0 < t := lt_of_le_of_ne ht (fun e => hstart.ne (e.symm ▸ heq.symm))
  have hcut : r t < α := by
    by_contra! h
    exact hm.ne (heq.symm.trans (zeroGap_before M h0 hsupport δ h))
  refine ⟨t, hpos, heq, fun s _ hs => ?_, fun s hs => ?_⟩
  · exact heq ▸ zeroGap_strict M hf h0 hb ha1 hsupport hδ hs hcut
  · have h : r s < r t := Real.exp_lt_exp.mpr (neg_lt_neg hs)
    exact heq ▸ zeroGap_strict M hf h0 hb ha1 hsupport hδ hs (h.trans hcut)

end ParticleReview
