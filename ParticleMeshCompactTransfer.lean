module

public import ParticleMeshCompact

/-! # Transfer of a weighted continuous test on a compact space

The exceptional event concerns only the distance between the two statistics.
The common complex weight may depend on both statistics and on the whole row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [CompactSpace E]

theorem mesh_compact_transfer (D : SamplerData d) (X Z : ∀ n, Noise D n → E)
    (hx : ∀ n, Measurable (X n)) (hz : ∀ n, Measurable (Z n))
    (hp : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw D n
      {ω | ε ≤ dist (X n ω) (Z n ω)}) atTop (𝓝 0))
    (W : ∀ n, Noise D n → ℂ) (hw : ∀ n, Measurable (W n)) (bw : ∀ n ω, ‖W n ω‖ ≤ 1)
    (f : E → ℂ) (hf : Continuous f) {c : ℂ}
    (h : Tendsto (fun n => ∫ ω, f (Z n ω) * W n ω ∂runLaw D n) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ ω, f (X n ω) * W n ω ∂runLaw D n) atTop (𝓝 c) := by
  let F : C(E,ℂ) := ⟨f,hf⟩
  have hb (y) : ‖f y‖ ≤ ‖F‖ := F.norm_coe_le_norm y
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hf'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_univ.uniformContinuousOn_of_continuous hf.continuousOn) _ he
  let A := fun n => {ω | δ ≤ dist (X n ω) (Z n ω)}
  have ha : Tendsto (fun n => (runLaw D n).real (A n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def,A] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hp δ hδ)
  have ht := ha.const_mul (2*‖F‖)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const he,Metric.tendsto_nhds.mp h _ he] with n hn hn'
  let μ := runLaw D n
  have hi (Y : Noise D n → E) (hy : Measurable Y) :
      Integrable (fun ω => f (Y ω) * W n ω) μ := by
    have hY : Integrable (fun ω => f (Y ω)) μ :=
      .of_bound (hf.measurable.comp hy).aestronglyMeasurable ‖F‖ (ae_of_all _ fun ω => hb (Y ω))
    exact hY.mul_bdd (hw n).aestronglyMeasurable (ae_of_all _ (bw n))
  have hm : MeasurableSet (A n) := measurableSet_le measurable_const ((hx n).dist (hz n))
  have hI := (integrable_const (μ := μ) (2*‖F‖)).indicator hm
  refine (dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt ?_ hn' |>.trans_le
    (show ε/3 + 2*‖F‖ * μ.real (A n) + ε/3 ≤ ε by linarith only [hn]))
  rw [dist_eq_norm,← integral_sub (hi _ (hx n)) (hi _ (hz n))]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ω, ε/3 + (A n).indicator (fun _ => 2*‖F‖) ω ∂μ := by
      refine integral_mono ((hi _ (hx n)).sub (hi _ (hz n))).norm
        ((integrable_const _).add hI) fun ω => ?_
      change ‖f (X n ω) * W n ω - f (Z n ω) * W n ω‖ ≤
        ε/3 + (A n).indicator (fun _ => 2*‖F‖) ω
      rw [← sub_mul,norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) (bw n ω)).trans
      by_cases hω : ω ∈ A n
      · rw [Set.indicator_of_mem hω,two_mul]
        exact (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans
          (le_add_of_nonneg_left he.le))
      · rw [Set.indicator_of_notMem hω,add_zero,← dist_eq_norm]
        exact (hf' _ (Set.mem_univ _) _ (Set.mem_univ _) (lt_of_not_ge hω)).le
    _ = _ := by
      rw [integral_add (integrable_const _) hI,integral_const,probReal_univ,one_smul,
        integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm (μ.real (A n))]

end ParticleReview.Shrinking
