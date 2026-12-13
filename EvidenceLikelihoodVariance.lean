module

public import FluidTrim
public import EvidenceCentre
import Mathlib.Probability.Moments.Variance

/-! # Nondegeneracy of likelihood variance under every deterministic live law -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
namespace NestedSampling
variable {d : ℕ}

/-- The normalized physical prior on the strict mass cut. -/
def trimmedLaw (M : Model d) (s : ℝ) : Measure (Point d) :=
  ENNReal.ofReal (r s)⁻¹ • M.prior.restrict {x | M.mass x < r s}

theorem integral_trimmedLaw (M : Model d) (s : ℝ) (f : Point d → ℝ) :
    ∫ x, f x ∂trimmedLaw M s = fluidLiveMean M s f := by
  rw [trimmedLaw, integral_smul_measure, fluidLiveMean_eq_setIntegral,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (show 0 ≤ r s from (Real.exp_pos _).le)), smul_eq_mul, div_eq_inv_mul]

theorem trimmedLaw_probability (M : Model d) {s : ℝ} (hs : 0 ≤ s) :
    IsProbabilityMeasure (trimmedLaw M s) := by
  have h := (integral_trimmedLaw M s (fun _ => 1)).trans (fluidLiveMean_one M hs)
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
  have hfin : trimmedLaw M s univ ≠ ⊤ := fun ht => by simp [ht] at h
  exact ⟨by simpa [ENNReal.ofReal_toReal hfin] using congrArg ENNReal.ofReal h⟩

theorem liveVariance_eq (M : Model d) {s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} (hf : MemLp f 2 (trimmedLaw M s)) :
    testCov (fluidLiveMean M s) f f = variance f (trimmedLaw M s) := by
  let := trimmedLaw_probability M hs
  simp only [variance_eq_sub hf, pow_two, testCov, ← integral_trimmedLaw]
  rfl

private theorem mass_ae_ne (M : Model d) (a : ℝ) : ∀ᵐ x ∂M.prior, M.mass x ≠ a := by
  have h : M.prior (M.mass ⁻¹' {a}) = 0 := by
    rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton a), M.map_mass]
    exact measure_singleton _
  simp only [ae_iff, not_not]
  exact h

/-- C1 (76). Every likelihood level is contained in a null mass shell. -/
theorem likelihood_liveVariance_pos (M : Model d) {t : ℝ} (ht : 0 ≤ t) :
    0 < testCov (fluidLiveMean M t) M.likelihood M.likelihood := by
  let := trimmedLaw_probability M ht
  have hL : MemLp M.likelihood 2 (trimmedLaw M t) :=
    MemLp.of_bound M.toSamplerData.likelihood_measurable.aestronglyMeasurable 1
      (ae_of_all _ fun x => (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x))
  rw [liveVariance_eq M ht hL]
  refine lt_of_le_of_ne (variance_nonneg _ _) fun he => ?_
  have hc := ae_eq_integral_of_variance_eq_zero hL he.symm
  obtain ⟨x, hx⟩ := hc.exists
  have hn : ∀ᵐ y ∂trimmedLaw M t, M.mass y ≠ M.mass x :=
    (ae_restrict_of_ae (mass_ae_ne M (M.mass x))).filter_mono (Measure.ae_smul_measure_le _)
  obtain ⟨y, hy, hne⟩ := (hc.and hn).exists
  rcases hne.lt_or_gt with h | h
  · exact ((M.likelihood_lt_iff_mass_lt x y).mpr h).ne (hx.trans hy.symm)
  · exact ((M.likelihood_lt_iff_mass_lt y x).mpr h).ne (hy.trans hx.symm)

/-- At time zero the strict live cut retains the whole prior. -/
theorem likelihood_priorVariance_pos (M : Model d) :
    0 < testCov (fun h => ∫ x, h x ∂M.prior) M.likelihood M.likelihood := by
  have h0 : fluidLiveMean M 0 = fun h => ∫ x, h x ∂M.prior := by
    funext h
    simp [fluidLiveMean, r, cutTest, M.mass_lt_one]
  exact h0 ▸ likelihood_liveVariance_pos M (le_refl 0)

private theorem liveMean_terminal_limit (M : Model d) {H : ℝ} (hH : 0 < H)
    {F : ℝ → Point d → ℝ} {g : Point d → ℝ}
    (hm : ∀ s ∈ Ioo 0 H, Measurable (F s))
    (hb : ∃ B : ℝ, ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B)
    (hlim : ∀ x, Tendsto (fun s => F s x) (𝓝[<] H) (𝓝 (g x))) :
    Tendsto (fun s => fluidLiveMean M s (F s)) (𝓝[<] H) (𝓝 (fluidLiveMean M H g)) := by
  have hr : Tendsto r (𝓝[<] H) (𝓝 (r H)) :=
    (Real.continuous_exp.comp (continuous_id : Continuous (id : ℝ → ℝ)).neg).continuousWithinAt
  obtain ⟨B,hB⟩ := hb
  unfold fluidLiveMean
  refine Tendsto.div ?_ hr (Real.exp_pos _).ne'
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => |B|)
  · filter_upwards [Ioo_mem_nhdsLT hH] with s hs
    exact (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      (hm s hs) measurable_const).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT hH] with s hs
    refine ae_of_all _ fun x => ?_
    unfold cutTest
    split
    · exact (hB s hs x).trans (le_abs_self B)
    · simp
  · exact integrable_const _
  · filter_upwards [mass_ae_ne M (r H)] with x hx
    rcases hx.lt_or_gt with h | h
    · simp only [cutTest, ite_eq_left h]
      apply (hlim x).congr'
      filter_upwards [hr.eventually (lt_mem_nhds h)] with s hs
      exact (ite_eq_left hs).symm
    · simp only [cutTest, ite_eq_right h.not_gt]
      apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually (gt_mem_nhds h)] with s hs
      exact (ite_eq_right (not_lt_of_ge (le_of_lt hs))).symm

/-- C1 (76), using bounded pointwise convergence and the null terminal mass shell. -/
theorem birthVariance_terminal_limit (M : Model d) {H : ℝ} (hH : 0 < H)
    {F : ℝ → Point d → ℝ} (hm : ∀ s ∈ Ioo 0 H, Measurable (F s))
    (hb : ∃ B : ℝ, ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B)
    (hlim : ∀ x, Tendsto (fun s => F s x) (𝓝[<] H) (𝓝 (r H * M.likelihood x))) :
    Tendsto (fun s => testCov (fluidLiveMean M s) (F s) (F s)) (𝓝[<] H)
      (𝓝 (r H ^ 2 * testCov (fluidLiveMean M H) M.likelihood M.likelihood)) := by
  have h1 := liveMean_terminal_limit M hH hm hb hlim
  obtain ⟨B,hB⟩ := hb
  have h2 := liveMean_terminal_limit M hH (F := fun s x => F s x * F s x)
    (g := fun x => r H ^ 2 * (M.likelihood x * M.likelihood x))
    (fun s hs => (hm s hs).mul (hm s hs))
    ⟨B * B, fun s hs x => by
      rw [abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (hB s hs x)⟩
    (fun x => by
      rw [show r H ^ 2 * (M.likelihood x * M.likelihood x) =
        (r H * M.likelihood x) * (r H * M.likelihood x) by ring]
      exact (hlim x).mul (hlim x))
  have hc (c : ℝ) (f : Point d → ℝ) :
      fluidLiveMean M H (fun x => c * f x) = c * fluidLiveMean M H f := by
    rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral, integral_const_mul, mul_div_assoc]
  have h := h2.sub (h1.mul h1)
  rw [hc, hc] at h
  unfold testCov
  convert h using 2
  ring

/-- C1 (77). A strictly positive terminal innovation variance gives positive
integrated variance on every nonempty horizon. -/
theorem birthVariance_integral_pos (M : Model d) {H : ℝ} (hH : 0 < H)
    {F : ℝ → Point d → ℝ} (hm : ∀ s ∈ Ioo 0 H, Measurable (F s))
    (hb : ∃ B : ℝ, ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B)
    (hi : IntegrableOn (fun s => testCov (fluidLiveMean M s) (F s) (F s)) (Ioo 0 H))
    (hlim : ∀ x, Tendsto (fun s => F s x) (𝓝[<] H) (𝓝 (r H * M.likelihood x))) :
    0 < ∫ s in Ioo 0 H, testCov (fluidLiveMean M s) (F s) (F s) := by
  have h := birthVariance_terminal_limit M hH hm hb hlim
  have hp := mul_pos (pow_pos (show 0 < r H from Real.exp_pos _) 2)
    (likelihood_liveVariance_pos M hH.le)
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hH).mp (h.eventually (lt_mem_nhds hp))
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    let := trimmedLaw_probability M hs.1.le
    have hF : MemLp (F s) 2 (trimmedLaw M s) :=
      MemLp.of_bound (hm s hs).aestronglyMeasurable _ (ae_of_all _ (hb.choose_spec s hs))
    rw [liveVariance_eq M hs.1.le hF]
    exact variance_nonneg _ _
  · have haH : a < H := ha
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (max a 0) H) ?_)
    · rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr
        (Ioo_subset_Ioo (le_max_right _ _) le_rfl), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt haH hH))
    · intro s hs
      exact (hsub ⟨(le_max_left _ _).trans_lt hs.1, hs.2⟩).ne'

end NestedSampling
