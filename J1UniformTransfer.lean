module

public import Challenge
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Uniform approximation and vector J₁ convergence (G5.31–32) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction
namespace NestedSampling
variable {H : ℝ} {ι : Type*} [Fintype ι]

/-- A continuous vector path viewed as a càdlàg path. -/
def continuousDPath (x : C(ClockInterval H, ι → ℝ)) : DPath H ι where
  val := x
  rightContinuous _ := x.continuous.continuousWithinAt
  leftLimit t := ⟨x t, x.continuous.continuousWithinAt⟩

private theorem tendsto_DPath_of_uniform
    {x : ℕ → C(ClockInterval H, ι → ℝ)} {z : C(ClockInterval H, ι → ℝ)}
    {y : ℕ → DPath H ι} {e : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 z))
    (he : Tendsto e atTop (𝓝 0)) (h : ∀ n t, ‖(y n).val t - x n t‖ ≤ e n) :
    Tendsto y atTop (𝓝 (continuousDPath z)) := by
  apply J1Sequence.tendsto
  refine ⟨fun _ => OrderIso.refl _, ?_, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    exact fun ε hε => Eventually.of_forall fun _ _ => by simpa
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have ht := he.add (tendsto_iff_dist_tendsto_zero.mp hx)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) + 0 < ε by simpa))] with n hn t
  change dist (z t) ((y n).val t) < ε
  rw [dist_comm]
  apply lt_of_le_of_lt _ hn
  exact (dist_triangle _ (x n t) _).trans (add_le_add (by rw [dist_eq_norm]; exact h n t)
    (ContinuousMap.dist_apply_le_dist t))

theorem continuous_continuousDPath :
    Continuous (continuousDPath (H := H) (ι := ι)) := by
  apply continuous_iff_seqContinuous.mpr
  intro x z hx
  exact tendsto_DPath_of_uniform hx (e := fun _ => 0) tendsto_const_nhds
    (fun n t => by simp [continuousDPath])

private theorem exists_uniform_DPath_radius (f : DPath H ι →ᵇ ℝ)
    {K : Set C(ClockInterval H, ι → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : DPath H ι, (∀ t, ‖y.val t - x t‖ ≤ δ) →
      dist (f y) (f (continuousDPath x)) < ε := by
  by_contra! h
  choose x hx y hy hd using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, _, φ, hφ, ht⟩ := hK.tendsto_subseq hx
  have hu := tendsto_DPath_of_uniform (y := y ∘ φ) ht
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (fun n => hy (φ n))
  have hv := (continuous_continuousDPath.tendsto z).comp ht
  have hw := ((f.continuous.tendsto _).comp hu).dist ((f.continuous.tendsto _).comp hv)
  rw [dist_self] at hw
  obtain ⟨n, hn⟩ := (hw.eventually (gt_mem_nhds hε)).exists
  exact (hd (φ n)).not_gt hn

private theorem integral_DPath_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → C(ClockInterval H, ι → ℝ)}
    {Y : Ω → DPath H ι} {E : Ω → ℝ} (f : DPath H ι →ᵇ ℝ)
    (hX : AEMeasurable X μ) (hY : Measurable Y) (hE : MemLp E 2 μ)
    (hb : ∀ ω t, ‖(Y ω).val t - X ω t‖ ≤ E ω)
    {K : Set C(ClockInterval H, ι → ℝ)} (hK : IsCompact K)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hu : ∀ x ∈ K, ∀ y : DPath H ι, (∀ t, ‖y.val t - x t‖ ≤ δ) →
      dist (f y) (f (continuousDPath x)) < ε) :
    dist (∫ ω, f (continuousDPath (X ω)) ∂μ) (∫ ω, f (Y ω) ∂μ) ≤
      ε + (μ.map X).real Kᶜ * (2 * ‖f‖) + (2 * ‖f‖ / δ) * lpNorm E 2 μ := by
  let B := toMeasurable μ (X ⁻¹' Kᶜ)
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have hI (V : Ω → DPath H ι) (hv : AEMeasurable V μ) :
      Integrable (fun ω => f (V ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable hv).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hI₁ := (integrable_const (μ := μ) (2 * ‖f‖)).indicator hB
  have hI₂ := (hE.integrable (by norm_num)).norm.const_mul (2 * ‖f‖ / δ)
  rw [dist_comm, dist_eq_norm, ← integral_sub (hI _ hY.aemeasurable)
    (hI (fun ω => continuousDPath (X ω)) (continuous_continuousDPath.measurable.comp_aemeasurable hX))]
  apply (norm_integral_le_of_norm_le (((integrable_const ε).add hI₁).add hI₂) _).trans
  · rw [integral_add' ((integrable_const ε).add hI₁) hI₂, integral_add' (integrable_const ε) hI₁,
      integral_const, integral_indicator_const _ hB, integral_const_mul,
      ← lpNorm_one_eq_integral_norm hE.aestronglyMeasurable]
    have heq : μ.real B = (μ.map X).real Kᶜ := by
      rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hX hK.measurableSet.compl,
        show B = toMeasurable μ (X ⁻¹' Kᶜ) from rfl, measure_toMeasurable]
    simp only [probReal_univ, one_mul, heq, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hE.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))
      (by positivity))
  refine ae_of_all _ fun ω => ?_
  simp only [Pi.add_apply]
  have ht := (norm_sub_le (f (Y ω)) (f (continuousDPath (X ω)))).trans
    (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
  have h0 : 0 ≤ (2 * ‖f‖ / δ) * ‖E ω‖ := by positivity
  by_cases hω : ω ∈ B
  · rw [indicator_of_mem hω]
    linarith
  rw [indicator_of_notMem hω, add_zero]
  by_cases he : E ω ≤ δ
  · have hk : X ω ∈ K := by
      by_contra hk
      exact hω (subset_toMeasurable μ (X ⁻¹' Kᶜ) (show ω ∈ X ⁻¹' Kᶜ from hk))
    rw [← dist_eq_norm]
    exact (hu _ hk _ (fun t => (hb ω t).trans he)).le.trans (le_add_of_nonneg_right h0)
  have hm := mul_le_mul_of_nonneg_left ((le_of_not_ge he).trans (le_abs_self _))
    (show 0 ≤ 2 * ‖f‖ / δ by positivity)
  rw [div_mul_cancel₀ _ hδ.ne', ← Real.norm_eq_abs] at hm
  linarith

/-- G5.32. An L² bound on the uniform vector error transfers a continuous
path CLT to the challenge's J₁ topology with the very same limit paths.
The identity clock works for all coordinates simultaneously. -/
theorem tendstoInDistribution_DPath_of_uniform_L2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω' : Type*} [MeasurableSpace Ω']
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : (n : ℕ) → Ω n → C(ClockInterval H, ι → ℝ)}
    {Y : (n : ℕ) → Ω n → DPath H ι} {Z : Ω' → C(ClockInterval H, ι → ℝ)}
    {E : (n : ℕ) → Ω n → ℝ}
    (hX : TendstoInDistribution X atTop Z μ ν) (hY : ∀ n, Measurable (Y n))
    (hE : ∀ n, MemLp (E n) 2 (μ n))
    (he : Tendsto (fun n => lpNorm (E n) 2 (μ n)) atTop (𝓝 0))
    (hb : ∀ n ω t, ‖(Y n ω).val t - X n ω t‖ ≤ E n ω) :
    TendstoInDistribution Y atTop (continuousDPath ∘ Z) μ ν := by
  have hC := hX.continuous_comp continuous_continuousDPath
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hY n).aemeasurable) hC.aemeasurable_limit).mpr
  intro f
  apply ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hC.forall_aemeasurable hC.aemeasurable_limit).mp hC f).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := isTightMeasureSet_of_isCompact_closure
    (hX.tendsto.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  let η := ε / 3 / (2 * ‖f‖ + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨δ,hδ,hu⟩ := exists_uniform_DPath_radius f hK (show 0 < ε / 3 by positivity)
  have hsmall := he.const_mul (2 * ‖f‖ / δ)
  rw [mul_zero] at hsmall
  filter_upwards [hsmall.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with n hn
  have hp' : ((μ n).map (X n)).real Kᶜ ≤ η :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp _ ⟨_, ⟨n,rfl⟩,rfl⟩)).trans_eq
      (ENNReal.toReal_ofReal hη.le)
  have hp'' := mul_le_mul_of_nonneg_right hp' (show 0 ≤ 2 * ‖f‖ by positivity)
  have hm : η * (2 * ‖f‖ + 1) = ε / 3 := div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  apply lt_of_le_of_lt (integral_DPath_bound f (hX.forall_aemeasurable n)
    (hY n) (hE n) (hb n) hK (by positivity) hδ hu)
  linarith

end NestedSampling
