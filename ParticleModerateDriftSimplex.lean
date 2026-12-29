module

public import ParticleModerateDriftResidual
import all RecordComparisonLimit

/-! # Fixed-depth terms of the tilted Volterra expansion -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {h : ℕ → ℝ}
  {ν : ∀ n, Measure (Noise M.toSamplerData n)} [∀ n, IsProbabilityMeasure (ν n)]
  {t : ℝ} {f : Point d → ℝ} {C : ℝ}

private theorem ordered_mark (hf : Measurable f) (hb : ∀ x, |f x| ≤ C)
    {k : ℕ} {u : Fin k → ℝ} (hu : u ∈ timeSimplex k 0 t) :
    Measurable (orderedResponse M u f) ∧ ∀ x, |orderedResponse M u f x| ≤ 2^k*C := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hgm := measurable_orderedResponse_of_angular M hm (fun a q _ _ => M.tau_eq_massAngularTrace hm a q)
    (u := fun _ : Unit => u) (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hf hb
  exact ⟨hgm.comp ((measurable_const (a := ())).prodMk measurable_id),
    abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu hb⟩

def depthResidual (M : Model d) (t : ℝ) (f : Point d → ℝ) (n k : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  comparisonSimplexIntegral M (recordComparisonResidual M n ω) t f k

theorem tilt_depth (hh : Scale h) (hv : Tilt (runLaw M.toSamplerData) h ν)
    (ht : 0 ≤ t) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) :
    (∀ k, Tendsto (fun n => lpNorm (depthResidual M t f n k) 2 (ν n) / h n) atTop (𝓝 0)) ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ k : ℕ,
      ‖lpNorm (depthResidual M t f n k) 2 (ν n) / h n‖ ≤ A*((2*t)^k/k.factorial) := by
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have hC := (abs_nonneg _).trans (hb 0)
  obtain ⟨A,hA,hdom⟩ := tilt_residual_dom M hh ht hv
  let G (n k : ℕ) (u : Fin k → ℝ) :=
    lpNorm (orderedRecordCoordinate M (recordComparisonResidual M n) t f u) 2 (ν n) / h n
  have hg : ∀ᶠ n in atTop, ∀ (k : ℕ) (u : Fin k → ℝ), u ∈ timeSimplex k 0 t →
      ‖G n k u‖ ≤ A*(2^k*C) := by
    filter_upwards [hh.pos,hdom] with n hn hd
    intro k u hu
    obtain ⟨hm,hb'⟩ := ordered_mark M hf hb hu
    unfold G
    rw [Real.norm_of_nonneg (div_nonneg lpNorm_nonneg hn.le)]
    exact hd _ (comparisonTime_mem ht' hu) _ hm _ hb'
  have hi (n k : ℕ) (hn : 0 < h n) :
      lpNorm (depthResidual M t f n k) 2 (ν n) / h n ≤
        ∫ u in timeSimplex k 0 t, G n k u := by
    unfold G
    rw [integral_div]
    exact div_le_div_of_nonneg_right (simplexIntegral_norm_le (ν n)
      (ordered_recordComparisonResidual_regular M n k ht' hf hb)) hn.le
  constructor
  · intro k
    let S := timeSimplex k 0 t
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr (timeSimplex_volume_lt_top k 0 t).ne
    have hlim : Tendsto (fun n => ∫ u in S, G n k u) atTop (𝓝 0) := by
      have hl := tendsto_integral_filter_of_dominated_convergence (l := atTop)
        (μ := volume.restrict S) (F := fun n => G n k) (f := fun _ => (0:ℝ))
        (fun _ => A*(2^k*C)) ?_ ?_ (integrable_const _) ?_
      · simpa using hl
      · filter_upwards with n
        obtain ⟨hm,B,hB⟩ := ordered_recordComparisonResidual_regular M n k ht' hf hb
        exact ((integrableOn_lpNorm_two_section volume (ν n) (measurableSet_timeSimplex _ _ _)
          (timeSimplex_volume_lt_top _ _ _) _ hm hB).div_const _).aestronglyMeasurable
      · filter_upwards [hg] with n hn
        exact (ae_restrict_mem (measurableSet_timeSimplex k 0 t)).mono (hn k)
      · filter_upwards [ae_restrict_mem (measurableSet_timeSimplex k 0 t)] with u hu
        obtain ⟨hm,hb'⟩ := ordered_mark M hf hb hu
        exact tilt_residual M hh hv (comparisonTime_mem ht' hu) hm hb'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hh.pos] with n hn using div_nonneg lpNorm_nonneg hn.le
    · filter_upwards [hh.pos] with n hn using hi n k hn
  · refine ⟨A*C,by positivity,?_⟩
    filter_upwards [hh.pos,hg] with n hn hg'
    intro k
    rw [Real.norm_of_nonneg (div_nonneg lpNorm_nonneg hn.le)]
    apply (hi n k hn).trans
    apply (le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
      (timeSimplex_volume_lt_top k 0 t) (hg' k)).trans ?_)
    have hvol := timeSimplex_real_volume_le k ht
    rw [sub_zero] at hvol
    apply (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ A*(2^k*C))).trans_eq
    rw [mul_pow]
    ring

/-- This tail estimate holds at a fixed row, before taking any population limit. -/
theorem depth_tail (ht : 0 ≤ t) (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) (n : ℕ)
    (μ : Measure (Noise M.toSamplerData n)) [IsProbabilityMeasure μ] :
    Tendsto (fun k => lpNorm (fun ω =>
      comparisonSimplexIntegral M (recordComparisonError M n ω) t f k) 2 μ) atTop (𝓝 0) := by
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  let B := 2 * Real.sqrt (population n) * (1+t) * C * (1+Real.exp (2*t))
  have hC := (abs_nonneg _).trans (hb 0)
  have hB : 0 ≤ B := by unfold B; positivity
  have hlim : Tendsto (fun k : ℕ => B*((2*t)^k / k.factorial)) atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial (2*t)).tendsto_atTop_zero.const_mul B
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ hlim
  intro k
  have hc : 0 ≤ B*((2*t)^k / k.factorial) := by positivity
  refine (lpNorm_mono_real (memLp_const (B*((2*t)^k / k.factorial))) ?_).trans_eq
    (by simp [Real.norm_of_nonneg hc])
  intro ω
  have hdom (u : Fin k → ℝ) (hu : u ∈ timeSimplex k 0 t) :
      ‖recordComparisonError M n ω (comparisonTime t u) (orderedResponse M u f)‖ ≤ B*2^k := by
    obtain ⟨hm,hb'⟩ := ordered_mark M hf hb hu
    have hs := comparisonTime_mem ht' hu
    apply (abs_sub _ _).trans ((add_le_add (abs_centeredRecord_le M n ω hs.1 hm hb')
      (abs_backwardNoise_le M n ω hs hb')).trans ?_)
    have hle : 2 * Real.sqrt (population n) * (1+comparisonTime t u) * (2^k*C) ≤
        2 * Real.sqrt (population n) * (1+t) * (2^k*C) := by
      gcongr
      exact hs.2
    exact (add_le_add hle le_rfl).trans_eq (by unfold B; ring)
  apply (norm_setIntegral_le_of_norm_le_const (timeSimplex_volume_lt_top k 0 t) hdom).trans
  have hvol := timeSimplex_real_volume_le k ht
  rw [sub_zero] at hvol
  apply (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ B*2^k)).trans_eq
  rw [mul_pow]
  ring

end ParticleReview.Moderate
