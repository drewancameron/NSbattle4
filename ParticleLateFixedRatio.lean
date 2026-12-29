module

public import ParticleLateRatioTransfer
public import ParticleLatePosteriorContrast
public import ParticleLatePosteriorFixed

/-! # Actual posterior variance at a fixed strict tolerance

A fixed positive tolerance uses the deterministic variance at its
finite crossing. The uncapped ratio and the fitted coefficients are
evaluated on the same row, including the stopping replacement. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {B δ t : ℝ}

theorem fixed_posterior_moments (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    let K := fun n ω => stopIndex M.toSamplerData n ω δ
    let P := fun n ω => gridPosterior (.gaussian M) f n ω (K n ω)
    let V := scheduledTotalVariance (.gaussian M) t (posteriorInfluence M f)
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, P n ω ∂runLaw M.toSamplerData n) - posteriorMean M f)) atTop (𝓝 0) ∧
    PosteriorContrastLimits M P (posteriorMean M f)
      (fun n ω => gridPosteriorVariance M f n ω (K n ω)) V := by
  intro K P V
  let μ := runLaw M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let g := posteriorInfluence M f
  let T := fun n ω => gridTotal S g n ω (K n ω)
  let X := fun n ω => Real.sqrt (population n) * (P n ω - posteriorMean M f)
  let Y := fun n ω => Real.sqrt (population n) * T n ω
  have hg := posteriorInfluence_bb M hf bf
  have hT : (PositivePayoff.likelihood M).observed S hδ g = T := by
    funext n ω
    rw [PositivePayoff.observed,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
  have hm n : Measurable (P n) :=
    measurable_gridPosterior_index M (k := K) hf (fun _ => measurable_stopIndex ..) n
  have hm' n : Measurable (T n) := hT ▸
    (PositivePayoff.likelihood M).measurable_observed S hδ hg.meas n
  have mp n : MemLp (P n) 2 (μ n) :=
    MemLp.of_bound (hm n).aestronglyMeasurable B
      (ae_of_all _ fun ω => abs_gridPosterior S bf n ω _)
  have mt n : MemLp (T n) 2 (μ n) :=
    MemLp.of_bound (hm' n).aestronglyMeasurable hg.bound.choose
      (ae_of_all _ fun ω => abs_gridTotal S hg.bound.choose_spec n ω _)
  have hx n : Measurable (X n) := ((hm n).sub_const _).const_mul _
  have hy n : Measurable (Y n) := (hm' n).const_mul _
  have mx n : MemLp (X n) 2 (μ n) := ((mp n).sub (memLp_const _)).const_mul _
  have my n : MemLp (Y n) 2 (μ n) := (mt n).const_mul _
  have hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, lpNorm (X n - Y n) 2 (μ n) ≤ ε := by
    intro ε hε
    filter_upwards [gaussian_posterior_delta M hf bf ε hε] with n hn
    apply (hn (K n)).lp
    intro ω
    simp only [Pi.sub_apply,X,Y,← mul_sub]
    exact le_rfl
  have h0 : ∫ x, g x ∂M.prior = 0 := posteriorInfluence_integral M hf bf
  obtain ⟨hv,hd,hb,hw⟩ := (PositivePayoff.likelihood M).clt S
    (RefreshSchedule.gaussian_reversible M) hδ ht ((likelihood_gap_eq M δ t).mpr heq)
    (f := g) hg.meas hg.bound.choose_spec
  have hs : (PositivePayoff.likelihood M).scaled S hδ g = Y := by
    funext n ω
    rw [PositivePayoff.scaled,hT,h0,sub_zero]
  rw [hs] at hd
  simp only [hT,h0,sub_zero] at hb hw
  have hby : Tendsto (fun n => ∫ ω, Y n ω ∂μ n) atTop (𝓝 0) :=
    hb.congr fun n => (integral_const_mul ..).symm
  have hvy : Tendsto (fun n => variance (Y n) (μ n)) atTop (𝓝 V) := by
    refine hw.congr fun n => ?_
    rw [show Y n = fun ω => Real.sqrt (population n) * T n ω from rfl,variance_const_mul,
      Real.sq_sqrt (by unfold population; positivity)]
  obtain ⟨hx0,hx2⟩ := transfer_second_moments hx hy mx my hc hby hvy
  have hclt := late_gaussian_limit (Z := fun _ => Y) (v := fun _ => V) hx
    (fun _ => hy) (fun _ n => (mx n).sub (my n))
    (fun ε hε => Eventually.of_forall fun _ => hc ε hε) (fun _ => hd)
    (fun _ => hv) tendsto_const_nhds
  have hvp : Tendsto (fun n => population n * variance (P n) (μ n)) atTop (𝓝 V) := by
    refine hx2.congr fun n => ?_
    unfold X
    rw [variance_const_mul,variance_sub_const (hm n).aestronglyMeasurable,
      Real.sq_sqrt (by unfold population; positivity)]
  have hu := gridPosteriorVariance_stopped M hf bf hδ ht heq
  refine ⟨hx0.congr fun n => ?_,hv,hclt,hvp,hu,?_,?_⟩
  · unfold X
    rw [integral_const_mul,integral_sub ((mp n).integrable (by norm_num))
      (integrable_const _),integral_const,probReal_univ,one_smul]
  · intro hp ε hε
    simpa only [div_div] using varianceRatio_of_common_limit μ
      (fun n ω => gridPosteriorVariance M f n ω (K n ω)) _ hp hvp hu.tends ε hε
  · intro hp
    simpa only [X,div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
      studentized_gaussian_rows hp hclt hu.meas hu.tends

end ParticleReview.Shrinking
