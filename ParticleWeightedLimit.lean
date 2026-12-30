module

public import ParticleLateTransferLaw
public import ParticleMeshCharApprox
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Convergence in law from centred truncations

A single small nonzero frequency suffices to identify the limiting
variance. Choose one fixed truncation with small error in probability,
then a frequency where its limiting characteristic function is close
to one. At that frequency the limiting modulus is positive, so taking
the logarithm recovers a finite variance. No row moment bound enters. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Intrinsic
open Shrinking

private theorem phase_bound {W : Type*} [MeasurableSpace W] {P : Measure W}
    [IsProbabilityMeasure P] {f g : W → ℝ} (hf : Measurable f) (hg : AEMeasurable g P)
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) (he : P.real {ω | ε ≤ |f ω - g ω|} ≤ ε) :
    dist (charFun (P.map f) u) (charFun (P.map g) u) ≤ (|u| + 2) * ε := by
  have hm : P.real {ω | ε ≤ |f ω - hg.mk g ω|} ≤ ε := by
    refine (measureReal_congr ?_).trans_le he
    filter_upwards [hg.ae_eq_mk] with ω hω
    simp only [hω]
  rw [Measure.map_congr hg.ae_eq_mk,dist_eq_norm,charFun_row hf.aemeasurable,
    charFun_row hg.measurable_mk.aemeasurable,add_mul]
  simpa only [mul_one,meshPhase] using meshPhase_integral_sub_le hf hg.measurable_mk
    (W := fun _ => 1) measurable_const (by simp) u hε hm

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {Y : ℕ → ∀ n, Ω n → ℝ} {V : ℕ → ℝ}
    (hx : ∀ n, Measurable (X n)) (hv : ∀ k, 0 ≤ V k)
    (hy : ∀ k, TendstoInDistribution (Y k) atTop id μ (gaussianReal 0 (V k).toNNReal))
    (he : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      (μ n).real {ω | ε ≤ |X n ω - Y k n ω|} ≤ η)

include hx hv hy he

private theorem common_phase_limit (u : ℝ) :
    ∃ c : ℂ, Tendsto (fun n => charFun ((μ n).map (X n)) u) atTop (𝓝 c) ∧
      Tendsto (fun k => (Real.exp (-(u^2/2)*V k) : ℂ)) atTop (𝓝 c) := by
  have hl (k) := (hy k).tendsto_charFun u
  simp only [Measure.map_id,charFun_centered _ (hv _) u] at hl
  apply late_limits hl
  intro ε hε
  have hp : 0 < |u| + 2 := by positivity
  have hd := div_pos hε hp
  filter_upwards [he _ hd _ hd] with k hk
  filter_upwards [hk] with n hn
  exact (phase_bound (hx n) ((hy k).forall_aemeasurable n) u hd hn).trans
    (mul_div_cancel₀ ε hp.ne').le

/-- A prescribed common limiting variance suffices for transfer to any
other row statistic with the same Gaussian approximation laws. -/
theorem gaussian_approximation_of_tendsto {v : ℝ} (hl : Tendsto V atTop (𝓝 v)) :
    TendstoInDistribution X atTop id μ (gaussianReal 0 v.toNNReal) := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hx n).aemeasurable) aemeasurable_id
  intro u
  obtain ⟨c,hc,hc'⟩ := common_phase_limit hx hv hy he u
  rw [Measure.map_id,charFun_centered _ (ge_of_tendsto' hl hv) u]
  have h := (Complex.continuous_ofReal.tendsto _).comp
    ((Real.continuous_exp.tendsto _).comp (hl.const_mul (-(u^2/2))))
  rwa [← tendsto_nhds_unique hc' h]

/-- The limiting variances of the approximants converge and the original
statistic has the resulting Gaussian limit, including variance zero.
The order is first the population limit at fixed truncation, then removal
of the truncation. -/
theorem gaussian_approximation :
    ∃ v : ℝ, 0 ≤ v ∧ Tendsto V atTop (𝓝 v) ∧
      TendstoInDistribution X atTop id μ (gaussianReal 0 v.toNNReal) := by
  have ht : (0:ℝ) < 1/10 := by norm_num
  obtain ⟨k,hk⟩ := (he _ ht _ ht).exists
  have hzero : Tendsto (fun u : ℝ => Real.exp (-(u^2/2)*V k)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun u : ℝ => Real.exp (-(u^2/2)*V k) := by fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u ∧ u < 1 :=
    eventually_mem_nhdsWithin.and ((tendsto_id'.mpr nhdsWithin_le_nhds).eventually_lt_const
      (show (0:ℝ) < 1 by norm_num))
  obtain ⟨u,⟨hu0,hu1⟩,hb⟩ :=
    (hu.and (hzero.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num))).exists
  obtain ⟨c,hc,hc'⟩ := common_phase_limit hx hv hy he u
  have hdist : dist c (Real.exp (-(u^2/2)*V k) : ℂ) ≤ (|u| + 2) * (1/10) := by
    have h := (hy k).tendsto_charFun u
    rw [Measure.map_id,charFun_centered _ (hv k)] at h
    exact le_of_tendsto (hc.dist h) (hk.mono fun n hn =>
      phase_bound (hx n) ((hy k).forall_aemeasurable n) u ht hn)
  have hpos : 0 < ‖c‖ := by
    rw [dist_comm,dist_eq_norm,abs_of_pos hu0] at hdist
    have h := (norm_sub_norm_le _ _).trans hdist
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at h
    linarith
  have ha : -(u^2/2) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hl : Tendsto V atTop (𝓝 (Real.log ‖c‖ / -(u^2/2))) := by
    refine ((hc'.norm.log hpos.ne').div_const (-(u^2/2))).congr fun i => ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp,
      mul_div_cancel_left₀ _ ha]
  exact ⟨_,ge_of_tendsto' hl hv,hl,gaussian_approximation_of_tendsto hx hv hy he hl⟩

end ParticleReview.Intrinsic
