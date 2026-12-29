module

public import ParticleTimeClosureDefs

/-! # Comparing the sampling law and fitted laws on a common scale

The scale is deterministic and positive on every row. The input mass is
allowed to have any relative error tending to zero. The other inputs are
the log pilot and the square root of the evidence fit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) (x : Point d) (δ t : ℕ → ℝ)

def error (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω)

def fitted (n : ℕ) (u : Ioi (0:ℝ)) (v w : ℝ) : Measure ℝ :=
  (meshFitLaw M (Real.log u.val, v,
    (population n)^(peakExponent M) / Real.sqrt (population n) * w) : Measure ℝ)

instance (n : ℕ) (u : Ioi (0:ℝ)) (v w : ℝ) :
    IsProbabilityMeasure (fitted M n u v w) := by unfold fitted; infer_instance

def Match : Prop :=
  ∃ (s : ℕ → ℝ) (Q : ProbabilityMeasure ℝ), (∀ n, 0 < s n) ∧
    NullSingletonClass (Q : Measure ℝ) ∧
    TendstoInDistribution (fun n ω => s n * error M δ t n ω) atTop id
      (runLaw M.toSamplerData) (Q : Measure ℝ) ∧
    ∀ (u : ℕ → Ioi (0:ℝ)) (v w : ℕ → ℝ),
      Tendsto (fun n => (u n).val / (population n * δ n)) atTop (𝓝 M.evidence) →
      Tendsto v atTop (𝓝 (Real.log (meshPeakCoefficient M x))) →
      Tendsto w atTop (𝓝 (Real.sqrt (lateVariance M / M.evidence^2))) →
      TendstoInDistribution (fun n (y : ℝ) => s n * y) atTop id
        (fun n => fitted M n (u n) (v n) (w n)) (Q : Measure ℝ)

/-- Pass from a projection of the limiting law to its image. -/
theorem limit_map {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type*} [MeasurableSpace A] {Q : Measure A} [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → ℝ} {f : A → ℝ} {R : Measure ℝ} [IsProbabilityMeasure R]
    (h : TendstoInDistribution X atTop f P Q) (he : Q.map f = R) :
    TendstoInDistribution X atTop id P R := by
  refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
  convert h.tendsto using 2
  exact congrArg nhds (Subtype.ext (Measure.map_id.trans he.symm))

end ParticleReview.Shrinking.TimeClosure
