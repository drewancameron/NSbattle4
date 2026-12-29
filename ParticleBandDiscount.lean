module

public import ParticleBandApprox
public import ParticleBandArray
public import ParticleBandVariance
public import ParticleBandTransferCLT
public import ParticleBandDriftLive

/-! # Gaussian law for the damped deficit on a fixed prefix

The response is computed for the infinite time endpoint. At finite J
we retain the damping factor at J, so the limiting variance is exactly
the truncated integral including the initial contribution. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d) (J : ℕ) {a : ℕ → ℝ}

theorem bandVariance_pos : 0 < bandVariance M x J :=
  add_pos_of_pos_of_nonneg (rareDecay_mem_Ioc M x 0).1
    (integral_nonneg fun s => mul_nonneg (exp_pos _).le (rareDecay_mem_Ioc M x s).1.le)

theorem bandDiscounted_measurable (b : ℝ) (n : ℕ) :
    Measurable (bandDiscounted M x J b n) := by
  have hm := measurable_gridTotal (.gaussian M) (rankMark_measurable M b) n (completed n J)
  exact (((hm.const_sub _).const_mul _).const_mul _).div_const _

private theorem source_measurable (b : ℝ) (n : ℕ) :
    Measurable (bandSource M x b J n) := by
  have hf := rankMark_measurable M b
  have hi (i) := ((RefreshSchedule.gaussian M).measurable_birthInnovation_completed n i _ hf
    ⟨1,rankMark_bound M b⟩).mono ((completedFiltration M.toSamplerData n).le _) le_rfl
  exact Measurable.div_const (Measurable.add
    ((Finset.measurable_fun_sum _ fun j _ =>
      (hf.comp ((measurable_pi_apply j).comp measurable_fst)).sub_const _).const_mul _)
    (Finset.measurable_fun_sum _ fun i _ => (hi i).const_mul _)) _

theorem band_discounted_of_drift (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop)
    (hd : Tendsto (fun n => bandCost M J (fun k => bandDriftGap M x (a k) k) n /
      sqrt (population n * a n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => bandDiscounted M x J (a n) n) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 (bandVariance M x J).toNNReal) := by
  obtain ⟨B,hB,h⟩ := band_live_error M J ha hs
  have hl : ∀ᶠ n in atTop,
      bandCost M J (fun k => bandLiveGap M (a k) k) n ≤ J * B * sqrt (population n * a n) := by
    filter_upwards [h,Peak.large_cut hs] with n hn hp
    exact band_live_cost M J hB hp.1.le hn
  have hsrc : TendstoInDistribution (fun n => bandSource M x (a n) J n) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 (bandVariance M x J).toNNReal) := by
    refine band_array_clt M J (c := fun _ => -bandResponse M x 0)
      (w := fun n i => -bandCoeff M x n (i+1)) (C := 1) ha hs ?_
      (band_bracket_error M x J hs hd hl) ?_
    · refine Eventually.of_forall fun n => ⟨?_,fun i _ => ?_⟩
      · simpa only [abs_neg,bandCoeff,Nat.cast_zero,zero_div] using bandCoeff_bound M x n 0
      · rw [abs_neg]; exact bandCoeff_bound ..
    · simp only [neg_sq,bandCoeff]
      exact band_response_variance M x J
  refine band_gaussian_transfer (Z := fun _ n => bandSource M x (a n) J n)
    (v := fun _ => bandVariance M x J) (fun _ => bandDiscounted_measurable ..)
    (fun _ _ => source_measurable ..) ?_ (fun _ => hsrc)
    (fun _ => (bandVariance_pos M x J).le) tendsto_const_nhds
  exact fun _ he => Eventually.of_forall fun _ =>
    band_fixed_approx M x J ha hs hd (by positivity : 0 ≤ (J:ℝ) * B) hl he he

end ParticleReview.Shrinking
