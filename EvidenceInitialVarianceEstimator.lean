module

public import EvidenceLikelihoodVariance
public import InitialEmpiricalCLT
public import StoppingPath

/-! # Initial likelihood variance estimation and scalar studentization -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Topology
namespace NestedSampling
variable {d : ℕ}

/-- At horizon zero, use the empirical likelihood variance with divisor
`N = n + 2`, computed from the initial cloud alone. -/
def initialEvidenceVariance (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  liveMean M.toSamplerData n ω 0 (fun x => M.likelihood x * M.likelihood x) -
    (liveMean M.toSamplerData n ω 0 M.likelihood) ^ 2

theorem measurable_initialEvidenceVariance (M : Model d) (n : ℕ) :
    Measurable (initialEvidenceVariance M n) := by
  have hm : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact (measurable_liveMean _ n 0 (hm.mul hm)).sub ((measurable_liveMean _ n 0 hm).pow_const 2)

/-- Consistency on the physical row laws. The limit is positive by
`likelihood_priorVariance_pos`. -/
theorem initialEvidenceVariance_consistent (M : Model d) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |initialEvidenceVariance M n ω -
        testCov (fun h => ∫ x, h x ∂M.prior) M.likelihood M.likelihood|}) atTop (𝓝 0) := by
  have hm : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  let f := fun x => M.likelihood x * M.likelihood x
  have hi : Integrable f M.prior := by
    apply M.integrable_likelihood.mono' (hm.mul hm).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (M.likelihood_pos x)]
      exact mul_le_of_le_one_right (M.likelihood_pos x).le (M.likelihood_le_one x)
  let p := (∫ x, f x ∂M.prior, ∫ x, M.likelihood x ∂M.prior)
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.1 - z.2 ^ 2) p := by fun_prop
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  have h := (initial_liveMean_lln M.toSamplerData (hm.mul hm) hi hδ).add
    (initial_liveMean_lln M.toSamplerData hm M.integrable_likelihood hδ)
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  by_contra hbad
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hbad
  have hz := hd (x := (liveMean M.toSamplerData n ω 0 f,
    liveMean M.toSamplerData n ω 0 M.likelihood)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hbad.1 hbad.2)
  rw [Real.dist_eq] at hz
  simp only [testCov, initialEvidenceVariance, mem_ofPred_eq, sq] at hω
  simp only [sq] at hz
  exact hz.not_ge hω

/-- C1 (5). The denominator vanishes with probability tending to zero. -/
theorem varianceEstimate_nonpositive_vanishes {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} {V : (n : ℕ) → Ω n → ℝ} {v : ℝ} (hv : 0 < v)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |V n ω - v|}) atTop (𝓝 0)) :
    Tendsto (fun n => μ n {ω | V n ω ≤ 0}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc v hv) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  exact le_trans (show v ≤ -(V n ω - v) by linarith [show V n ω ≤ 0 from hω]) (neg_le_abs _)

/-- A consistent scalar variance estimate on the same row suffices, without
independence. Division at a zero estimate uses Lean's totalized division. -/
theorem studentized_gaussian_rows {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X V : (n : ℕ) → Ω n → ℝ} {v : ℝ} (hv : 0 < v)
    (hX : TendstoInDistribution X atTop id μ (gaussianReal 0 v.toNNReal))
    (hm : ∀ n, Measurable (V n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {ω | ε ≤ |V n ω - v|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => X n ω / Real.sqrt (V n ω)) atTop id μ
      (gaussianReal 0 1) := by
  have hcont : ContinuousAt (fun t : ℝ => (Real.sqrt t)⁻¹) v :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hv).ne'
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2)
    (c := (Real.sqrt v)⁻¹) (by fun_prop) hX (fun n => (hm n).sqrt.inv) (by
      intro ε hε
      obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hcont ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc δ hδ) (fun _ => bot_le)
      intro n
      apply measure_mono
      intro ω hω
      by_contra! hbad
      simp only [mem_ofPred_eq, not_le] at hbad
      rw [← Real.dist_eq] at hbad
      exact (by simpa only [Real.dist_eq] using hd hbad : |(Real.sqrt (V n ω))⁻¹ -
        (Real.sqrt v)⁻¹| < ε).not_ge hω)
  simp only [← div_eq_mul_inv, id_eq] at h
  refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! h.tendsto using 2
  have hs : NNReal.mk (Real.sqrt v ^ 2) (sq_nonneg _) = v.toNNReal :=
    Subtype.ext (by simp [Real.sq_sqrt hv.le, Real.toNNReal_of_nonneg hv.le])
  simp [gaussianReal_map_div_const, hs, (Real.toNNReal_pos.mpr hv).ne']

/-- The horizon-zero studentized CLT uses only the observed initial cloud. -/
theorem initialEvidence_studentized_clt (M : Model d) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (liveMean M.toSamplerData n ω 0 M.likelihood - ∫ x, M.likelihood x ∂M.prior) /
        Real.sqrt (initialEvidenceVariance M n ω)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 1) := by
  refine studentized_gaussian_rows (likelihood_priorVariance_pos M) ?_
    (measurable_initialEvidenceVariance M) (initialEvidenceVariance_consistent M)
  have hm : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hL : MemLp M.likelihood 2 M.prior :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x =>
      (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x))
  have h := initial_liveMean_clt M.toSamplerData hm hL
  have he : variance M.likelihood M.toSamplerData.prior =
      testCov (fun h => ∫ x, h x ∂M.prior) M.likelihood M.likelihood := by
    change variance M.likelihood M.prior = _
    rw [variance_eq_sub hL, pow_two, pow_two]
    rfl
  rw [he] at h
  exact h

end NestedSampling
