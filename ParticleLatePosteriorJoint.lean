module

public import ParticleLatePosteriorContrast
public import ParticleLateRatioApprox

/-! # Joint posterior inference with mixed observation indices

The actual covariance on the original scale and the joint Gaussian
limit use the same matrix, including when different coordinates are
stopped at different tolerances. The fitted contrast uses one common
late prefix of that row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d p : ℕ} {M : Model d}

private theorem posterior_report_scale
    {X : ∀ n, Noise M.toSamplerData n → Fin p → ℝ}
    {m : Fin p → ℝ} {K : Fin p → Fin p → ℝ}
    (h : ReportScale M (fun n ω i => X n ω i - m i) (fun _ => 0) K) :
    ReportScale M X m K := by
  have hx (i n) : MemLp (fun ω => X n ω i) 2 (runLaw M.toSamplerData n) := by
    convert (h.memLp i n).add (memLp_const (m i)) using 1
    funext ω
    simp only [Pi.add_apply,sub_add_cancel]
  refine ⟨hx,fun i => (h.bias i).congr fun n => ?_,fun i j => (h.covariance i j).congr fun n => ?_⟩
  · rw [sub_zero,integral_sub ((hx i n).integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  · rw [covariance_sub_const_left ((hx i n).integrable (by norm_num)),
      covariance_sub_const_right ((hx j n).integrable (by norm_num))]

/-- Each finite event rule may depend on the entire stream. For the
strict stop at any deterministic positive tolerance tending to zero,
`gaussian_late_stop` supplies the required lower bound. The covariance
can be singular. -/
theorem gaussian_late_posterior_joint (M : Model d) (F : Fin p → Point d → ℝ)
    (hf : ∀ i, BB (F i)) (k : Fin p → EventRule M)
    (hm : ∀ i n, Measurable (k i n))
    (hl : ∀ i (l : ℕ), ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k i n ω) :
    let K := lateMatrix (.gaussian M) (fun i => posteriorInfluence M (F i))
    let X := fun n ω i => gridPosterior (.gaussian M) (F i) n ω (k i n ω)
    let m := fun i => posteriorMean M (F i)
    let W := fun n ω i => Real.sqrt (population n) * (X n ω i - m i)
    K.PosSemidef ∧ ReportScale M X m K ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (W n ω)) atTop id
        (runLaw M.toSamplerData) (multivariateGaussian 0 K) ∧
      ∀ (c : Fin p → ℝ) {J : EventRule M}, (∀ n, Measurable (J n)) →
        (∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) →
        PosteriorContrastLimits M (fun n ω => ∑ i, c i * X n ω i) (∑ i, c i * m i)
          (fun n ω => (∑ b, (∑ i, c i * gridPosteriorScore M (F i) n ω (J n ω) b)^2) /
            population n)
          (∑ i, ∑ j, c i * c j * K i j) := by
  intro K X m W
  have hx (i) := gaussian_late_posterior_approx M (hf i).meas (hf i).bound.choose_spec (hm i) (hl i)
  have hg (i) := posteriorInfluence_bb M (hf i).meas (hf i).bound.choose_spec
  have hi (i) := posteriorInfluence_integral M (hf i).meas (hf i).bound.choose_spec
  obtain ⟨hp,hs,hd⟩ := lateJointCLT (V := fun n ω i => X n ω i - m i)
    (RefreshSchedule.gaussian_reversible M) hg hx
  simp only [hi,sub_zero] at hs hd
  exact ⟨hp,posterior_report_scale hs,hd,fun c {_} => latePosteriorContrast (X := X) hf hx c⟩

end ParticleReview.Shrinking
