module

public import ParticleLateRatioError
public import ParticleLatePosterior
public import ParticleLateJoint

/-! # Actual posterior moments and variance estimation

The centered posterior estimate on the original row is approximated in
L² at root-population scale by a signed completed total. It can therefore
be used directly in the joint covariance and contrast theorems. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {B : ℝ} {k : EventRule M}

theorem gaussian_late_posterior_approx (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    LateApprox (.gaussian M) (posteriorInfluence M f)
      (fun n ω => gridPosterior (.gaussian M) f n ω (k n ω) - posteriorMean M f) := by
  let S := RefreshSchedule.gaussian M
  let g := posteriorInfluence M f
  let X := fun n ω => gridPosterior S f n ω (k n ω) - posteriorMean M f
  let Y := fun n ω => gridTotal S g n ω (k n ω)
  have hg := posteriorInfluence_bb M hf bf
  have hy : LateApprox S g Y := (gaussian_uniformLate M hg.meas hg.bound.choose_spec).index
    hg.meas hg.bound.choose_spec hm hl
  have hx := measurable_gridPosterior_index M hf hm
  refine ⟨fun n => (hx n).sub_const _,fun n => ?_,?_⟩
  · exact (MemLp.of_bound (hx n).aestronglyMeasurable B
      (ae_of_all _ fun ω => abs_gridPosterior S bf n ω (k n ω))).sub (memLp_const _)
  intro ε hε
  filter_upwards [hy.2.2 _ (half_pos hε)] with l hl'
  filter_upwards [hl',gaussian_posterior_delta M hf bf _ (half_pos hε)] with n hn hd
  have ht : MemLp (totalAt S l g n) 2 (runLaw M.toSamplerData n) :=
    MemLp.of_bound (measurable_totalAt S l hg.meas n).aestronglyMeasurable hg.bound.choose
      (ae_of_all _ fun ω => abs_gridTotal S hg.bound.choose_spec n ω _)
  have ht' := L2Cap.of_norm (((hy.2.1 n).sub ht).const_mul (Real.sqrt (population n))) hn
  apply (((hd (k n)).add ht').weaken (add_halves ε).le).lp
  intro ω
  change |Real.sqrt (population n) * (X n ω - totalAt S l g n ω)| ≤ _
  rw [show X n ω - totalAt S l g n ω = (X n ω - Y n ω) + (Y n ω - totalAt S l g n ω)
    by ring,mul_add]
  exact abs_add_le ..

/-- The relative comparison uses the variance of the actual ratio.
The scaled bias and variance assertions include degenerate observables. -/
theorem gaussian_late_posterior_moments (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    let V := lateMarkVariance (.gaussian M) (posteriorInfluence M f)
    let P := fun n ω => gridPosterior (.gaussian M) f n ω (k n ω)
    let w := fun n => variance (P n) (runLaw M.toSamplerData n)
    LatePosteriorLimits M f k V ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, P n ω ∂runLaw M.toSamplerData n) - posteriorMean M f)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * w n) atTop (𝓝 V) ∧
    (0 < V → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(gridPosteriorVariance M f n ω (k n ω) / population n) / w n - 1|}) atTop (𝓝 0)) := by
  intro V P w
  have h := gaussian_late_posterior_approx M hf bf hm hl
  have hg := posteriorInfluence_bb M hf bf
  obtain ⟨v,hv⟩ := gaussian_late_posterior M hf bf hm hl
  have he : V = v := hv.mark.limit.limUnder_eq
  rw [← he] at hv
  have hx := measurable_gridPosterior_index M hf hm
  have hw : Tendsto (fun n => population n * w n) atTop (𝓝 V) := by
    refine (h.variance (RefreshSchedule.gaussian_reversible M) hg).congr fun n => ?_
    rw [variance_sub_const (hx n).aestronglyMeasurable]
  refine ⟨hv,?_,hw,fun hp ε hε => ?_⟩
  · obtain ⟨_,_,_,_,hb,_⟩ := h.clt (RefreshSchedule.gaussian_reversible M)
      hg.meas hg.bound.choose_spec
    refine hb.congr fun n => ?_
    have hi : Integrable (P n) (runLaw M.toSamplerData n) :=
      Integrable.of_bound (hx n).aestronglyMeasurable B
        (ae_of_all _ fun ω => abs_gridPosterior _ bf n ω (k n ω))
    rw [posteriorInfluence_integral M hf bf,sub_zero,integral_sub hi (integrable_const _),
      integral_const,probReal_univ,one_smul]
  · simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
      (fun n ω => gridPosteriorVariance M f n ω (k n ω)) _ hp hw hv.fit.tends ε hε

end ParticleReview.Shrinking
