module

public import ParticleAdaptiveMarkedSource
public import ParticleAdaptiveMarkedTransfer
public import ParticleAdaptiveMarkedTime

/-! # Completed adaptive totals of bounded measurable marks

One source law works for both raw rules and every measurable observation
index consistent for a deterministic physical time. Only the time integral
of the live comparison is needed. No pointwise continuity or limiting value
for the mark's shell mean is assumed. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview

variable {d : ℕ} (M : Model d) {κ H t B : ℝ} {f : Point d → ℝ}

/-- The scalar output of the three-record source at a fixed clock value. -/
def borelTotalAt (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    (u : ClockInterval H) : LimitPaths H (Fin 3) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ u).comp (borelTotalMap M hH f hf hb)

/-- Common variance formula and Gaussian law for the two samplers.
The index may be unbounded and need not be a stopping time. -/
theorem adaptiveBorelTotalLaw (hκ : 0 < κ) (hH : 0 ≤ H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin 3)),
      RawPhysicalEvaluations M κ (borelTotalSource hf hb) Q ∧
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      ∀ {t : ℝ} (ht : t ∈ Ico 0 H) (K : ∀ n, Noise M.toSamplerData n → ℕ),
      (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (variance (borelTotalAt M hH hf hb ⟨t,ht.1,ht.2.le⟩)
          Q.toMeasure).toNNReal) := by
  let G := borelTotalSource hf hb
  obtain ⟨Q,hQ,both⟩ := commonRawGaussianPhysicalPathLaw_with_moments M hκ hH G
  refine ⟨Q,hQ,?_⟩
  intro A hA t ht K hK hc
  have h := both A hA
  obtain ⟨E,hE,he⟩ := borelTotalSource_approx hκ hH hA hf hb
    (raw_integrated_liveResidual_rowL2 hκ hH hA hf hb)
  let D := borelTotalAt M hH hf hb ⟨t,ht.1,ht.2.le⟩
  have hy := A.marked_random_time hf ht K hK hc Q (borelTotalMap M hH f hf hb)
    (A.physicalPolygonPath G H) (rawPhysical_polygon h)
    (A.measurable_physicalPolygonPath G H) E hE he
  refine ⟨hy.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! hy.tendsto using 2
  have hg : Q.toMeasure.map (fun w => borelTotalMap M hH f hf hb w ⟨t,ht.1,ht.2.le⟩) =
      gaussianReal 0 (variance D Q.toMeasure).toNNReal := rawPhysical_linear hQ h D
  simp [hg, D]

/-- A scalar version with the auxiliary clock horizon chosen internally. -/
theorem adaptiveBorelTotalCLT (hκ : 0 < κ) (ht : 0 ≤ t)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 V.toNNReal) := by
  have hu : t ∈ Ico 0 (t+1) := ⟨ht, by linarith⟩
  obtain ⟨Q,_,both⟩ := adaptiveBorelTotalLaw M hκ (ht.trans hu.2.le) hf hb
  exact ⟨_,variance_nonneg _ _,fun A hA => both A hA hu⟩

end ParticleReview
