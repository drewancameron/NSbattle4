module

public import ParticleMeshHitTime

/-! # Strict-hit expansion in the empirical rescaled rank moment

The exact crossing is retained. At the critical exponent the coefficient
of the corrected evidence fluctuation is the reciprocal of the evidence. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ p c : ℝ}

theorem mesh_time_expansion_of_peak (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hp : 0 < p) (hhalf : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hc : MeshPeak M p c) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
        (population n)^(p-1/2) * (sqrt (population n) *
          (normalizedRemainder M δ n ω - M.evidence)) / M.evidence -
        c * (meshMoment M p n ω (meshIndex (ρ * M.evidence) n) -
          (ρ * M.evidence)^p / (p+1))|}) atTop (𝓝 0) := by
  let E := fun n => {ω |
    ε ≤ |(population n)^p * (t n - firstHitTime M (δ n) n ω) -
      (population n)^(p-1/2) * (sqrt (population n) *
        (normalizedRemainder M δ n ω - M.evidence)) / M.evidence -
      c * (meshMoment M p n ω (meshIndex (ρ * M.evidence) n) -
        (ρ * M.evidence)^p / (p+1))|}
  suffices h : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 0) by
    have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  have he : 0 < ε/3 := by positivity
  obtain ⟨A,hA,ha⟩ := gaussian_mesh_cutoff_population M (ρ*M.evidence) (half_pos hη)
  have hl := mesh_time_linear M hδ hr hρ ht hp hhalf hpeak _ he
  have hf := mesh_peak_fluid M hp hc hδ hr hρ ht
  filter_upwards [ha,hl.eventually_lt_const (half_pos hη),mesh_peak_live M hp hc hA he,
    Metric.tendsto_nhds.mp hf _ he] with n hn hl' hJ hf'
  rw [Real.dist_eq] at hf'
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hn hl').trans_eq (add_halves η)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hb
  have hj := hJ ω _ (lt_of_not_ge hb)
  by_contra hsmall
  rw [Set.mem_ofPred_eq] at hsmall
  have hh := abs_lt.mp (lt_of_not_ge hsmall)
  have hN : 0 < population n := by unfold population; positivity
  have hid : (population n)^(p-1/2) * sqrt (population n) = (population n)^p := by
    rw [sqrt_eq_rpow,← Real.rpow_add hN,sub_add_cancel]
  unfold E at hω
  rw [Set.mem_ofPred_eq,← mul_assoc ((population n)^(p-1/2)),hid] at hω
  rw [mul_div_assoc] at hω
  rw [mul_div_assoc] at hf'
  apply hω.not_gt
  apply abs_lt.mpr
  constructor <;> linarith only [hh,abs_le.mp hj,abs_lt.mp hf']

end ParticleReview.Shrinking
