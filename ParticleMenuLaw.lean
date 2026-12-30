module

public import ParticleMenuTracking

/-! # Common Gaussian limits for bounded marks at random indices

The covariance is specified by the full record, the moving marked cut
and the moving unit cut. The observation need only be measurable and
consistent for the specified time. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview

variable {d : ℕ} (M : Model d) (O : MenuOracle M) {A₀ : AdaptiveRule M}
  {H t B : ℝ} {f : Point d → ℝ}

/-- Common variance formula and Gaussian law for every tracking sampler.
The index may be unbounded and need not be a stopping time. -/
theorem menuTotalLaw (h₀ : A₀.Follows O) (hH : 0 ≤ H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 3)),
      MenuCutEvaluations M (borelTotalTests hf hb) (menuXiCov M O) Q ∧
      ∀ A : AdaptiveRule M, A.Follows O →
      ∀ {t : ℝ} (ht : t ∈ Ico 0 H) (K : ∀ n, Noise M.toSamplerData n → ℕ),
      (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (variance (borelTotalAt M hH hf hb ⟨t,ht.1,ht.2.le⟩)
          Q.toMeasure).toNNReal) := by
  obtain ⟨Q,hQ,h₂,hpath⟩ := h₀.common hH (borelTotalTests hf hb)
  refine ⟨Q,hQ,?_⟩
  intro A hA t ht K hK hc
  obtain ⟨_,W,E,hsel,_⟩ := hA H hH
  exact A.menu_marked_clt W E hsel hH hf hb hQ h₂ (hpath A hA) ht K hK hc

/-- A scalar version with the auxiliary clock horizon chosen internally. -/
theorem menuTotalCLT (h₀ : A₀.Follows O) (ht : 0 ≤ t)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A.Follows O →
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 V.toNNReal) := by
  have hu : t ∈ Ico 0 (t+1) := ⟨ht, by linarith⟩
  obtain ⟨Q,_,both⟩ := menuTotalLaw M O h₀ (ht.trans hu.2.le) hf hb
  exact ⟨_,variance_nonneg _ _,fun A hA => both A hA hu⟩

end ParticleReview
