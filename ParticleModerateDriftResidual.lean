module

public import ParticleModerateDriftLocal

/-! # Time integration of the tilted drift residual -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {h : ℕ → ℝ}
  {ν : ∀ n, Measure (Noise M.toSamplerData n)} [∀ n, IsProbabilityMeasure (ν n)]

private theorem tilt_mem_diff (n : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    MemLp ((fun ω => recordComparisonResidual M n ω t f) - (fun ω => integratedRecordResidual M H n ω t f))
      2 (ν n) := by
  let R (ω) := recordComparisonResidual M n ω t f
  let D (ω) := integratedRecordResidual M H n ω t f
  let B := 2*C/Real.sqrt (population n)
  have he : R-D = fun ω => (population n*t-completed n t) *
      birthInnovation M.toSamplerData n (completed n t) f ω / Real.sqrt (population n) := by
    funext ω
    exact (recordComparisonResidual_sub_integrated M n ω ht hf hb).trans
      (scaled_birthNoiseAt_sub_completed M.toSamplerData n ω _ _)
  have hm : Measurable (R-D) := by
    rw [he]
    exact (((measurable_birthInnovation_completed M.toSamplerData n (completed n t) f hf ⟨C,hb⟩).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl).const_mul _).div_const _
  have hbd (ω) : |(R-D) ω| ≤ B := abs_recordComparisonResidual_sub_integrated_le M n ω ht hf hb
  exact .of_bound hm.aestronglyMeasurable B (ae_of_all _ hbd)

private theorem tilt_residual_le (n : ℕ)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (ν n) ≤
      lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2 (ν n) +
        2*C/Real.sqrt (population n) := by
  let μ := ν n
  let R (ω) := recordComparisonResidual M n ω t f
  let D (ω) := integratedRecordResidual M H n ω t f
  let B := 2*C/Real.sqrt (population n)
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (hb 0); dsimp [B]; positivity
  have hbd (ω) : |(R-D) ω| ≤ B := abs_recordComparisonResidual_sub_integrated_le M n ω ht hf hb
  have hmem : MemLp (R-D) 2 μ := tilt_mem_diff M n ht hf hb
  have hnorm : lpNorm (R-D) 2 μ ≤ B := (lpNorm_mono_real (memLp_const B) hbd).trans_eq
    (by simp [Real.norm_eq_abs,abs_of_nonneg hB])
  change lpNorm R 2 μ ≤ lpNorm D 2 μ + B
  calc
    _ = lpNorm ((R-D)+D) 2 μ := by rw [sub_add_cancel]
    _ ≤ lpNorm (R-D) 2 μ + lpNorm D 2 μ := lpNorm_add_le hmem (by norm_num)
    _ ≤ _ := by linarith

private theorem tilt_integral (n : ℕ) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (hn : 0 < h n) :
    lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (ν n) / h n ≤
      (∫ s in Ioo 0 t, lpNorm (driftResidualIntegrand M H n f s) 2 (ν n) / h n) +
        2*C / h n := by
  obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular M n ht hf hb
  apply (div_le_div_of_nonneg_right (tilt_residual_le M n ht hf hb) hn.le).trans
  rw [add_div, integral_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ hn.le
    simp only [integratedRecordResidual,intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
    exact lpNorm_setIntegral_le_setIntegral_lpNorm volume (ν n) measurableSet_Ioo (by simp)
      (driftResidualIntegrand M H n f) hm hb'
  · have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_div_of_nonneg_right (div_le_self (mul_nonneg zero_le_two
      ((abs_nonneg _).trans (hb 0))) (by simpa using Real.sqrt_le_sqrt hN)) hn.le

theorem tilt_residual_dom (hh : Scale h) {H : ℝ} (hH : 0 ≤ H)
    (hv : Tilt (runLaw M.toSamplerData) h ν) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H, ∀ (f : Point d → ℝ), Measurable f →
      ∀ C : ℝ, (∀ x, |f x| ≤ C) →
        lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (ν n) / h n ≤ A*C := by
  obtain ⟨K,hK,hdom⟩ := tilt_dom M hh hH hv
  refine ⟨H*K+2,by positivity,?_⟩
  filter_upwards [hdom,hh.grow.eventually (eventually_ge_atTop 1)] with n hn hp
  intro t ht f hf C hb
  have hC := (abs_nonneg _).trans (hb 0)
  have hpos : 0 < h n := zero_lt_one.trans_le hp
  apply (tilt_integral M (ν := ν) n ht hf hb hpos).trans
  rw [add_mul]
  apply add_le_add _ (div_le_self (by positivity) hp)
  have hi (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ‖lpNorm (driftResidualIntegrand M H n f s) 2 (ν n) / h n‖ ≤ K*C := by
    rw [Real.norm_of_nonneg (div_nonneg lpNorm_nonneg hpos.le)]
    exact hn s ⟨hs.1,hs.2.trans_le ht.2⟩ f hf C hb
  apply (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
    (μ := volume) (s := Ioo 0 t) (by simp) hi).trans ?_)
  rw [Real.volume_real_Ioo,sub_zero,max_eq_left ht.1,mul_comm (K*C),mul_assoc]
  exact mul_le_mul_of_nonneg_right ht.2 (by positivity)

theorem tilt_residual (hh : Scale h) (hv : Tilt (runLaw M.toSamplerData) h ν)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (ν n) / h n)
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hdom⟩ := tilt_dom M hh (ht.1.trans ht.2) hv
  let S := Ioo (0:ℝ) t
  let F (n : ℕ) (s : ℝ) := lpNorm (driftResidualIntegrand M H n f s) 2 (ν n) / h n
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (by simp [S])
  have hi : Tendsto (fun n => ∫ s in S, F n s) atTop (𝓝 0) := by
    have hl := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (μ := volume.restrict S) (F := F) (f := fun _ => (0:ℝ))
      (fun _ => K*C) ?_ ?_ (integrable_const _) ?_
    · simpa using hl
    · filter_upwards with n
      obtain ⟨hm,b,hb'⟩ := driftResidualIntegrand_regular M n ht hf hb
      exact ((integrableOn_lpNorm_two_section volume (ν n) measurableSet_Ioo
        (by simp) _ hm hb').div_const _).aestronglyMeasurable
    · filter_upwards [hdom,hh.pos] with n hn hp
      filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg (div_nonneg lpNorm_nonneg hp.le)).trans_le
        (hn s ⟨hs.1,hs.2.trans_le ht.2⟩ f hf C hb)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo,
        ae_hasDerivAt_prior_cut M t hf hb] with s hs hd
      exact tilt_local M hh hv (H := H) ⟨hs.1,hs.2.trans_le ht.2⟩ hf hb hd
  have hlim := hi.add (Tendsto.const_div_atTop hh.grow (2*C))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le
  · filter_upwards [hh.pos] with n hn using tilt_integral M n ht hf hb hn

end ParticleReview.Moderate
