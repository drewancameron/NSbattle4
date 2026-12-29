module

public import ParticleConullPathTransfer
public import ParticleConullPathScale
public import ParticleConullCovariance

/-! # Completed signed totals on the target input law

Use every deletion through the completed grid index and the live remainder
after the last replacement. Raw paths, uniform polygons, and both sets of
moments have the same limit, with covariance computed on the target. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : Presentation S E) (F : Fin a → E → ℝ) {H : ℝ}

def targetTotalValue (n : ℕ) (ζ : TargetNoise M E n) (t : ℝ) (i : Fin a) : ℝ :=
  Real.sqrt (population n) * (P.targetTotalAt t (F i) n ζ - ∫ y, F i y ∂P.prior)

def nativeTotalPathCov (K : Fin M.T → Kernel E E) (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  P.targetTotalCov K s (F i) t (F j)

theorem finiteJumpExpansion_targetTotal (hf : ∀ i, Measurable (F i)) (hH : 0 ≤ H) (n : ℕ) :
    finiteJumpExpansion (fun ζ (t : ClockInterval H) => P.targetTotalValue F n ζ t) := by
  let z (k : ℕ) (ζ : TargetNoise M E n) (i : Fin a) :=
    P.targetTotalValue F n ζ (k / population n) i
  have hz (k) : Measurable (z k) := Measurable.of_eval fun i =>
    ((P.measurable_targetTotalAt _ (hf i) n).sub_const _).const_mul _
  simpa only [z, targetTotalValue, targetTotalAt, completed_grid, ContinuousMap.zero_apply,
    sub_zero] using! finiteJumpExpansion_completed n hH z hz 0

variable [MeasurableEq E]

theorem targetTotalValue_inputs_ae (hrev : S.Reversible) (hf : ∀ i, Measurable (F i)) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, P.targetTotalValue F n (P.inputs n ω) =
      totalValue S (fun i => F i ∘ P.encode) n ω := by
  filter_upwards [P.observations_ae hrev n] with ω hω
  funext t i
  rw [targetTotalValue, hω.2.2.1, prior, integral_map P.measurable_encode.aemeasurable
    (hf i).aestronglyMeasurable]
  rfl

/-- The closed horizon can be zero. Signed marks and repeated coordinates are allowed. -/
theorem targetTotalPathCLT (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ y, |F i y| ≤ C) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      PathLimit P.targetLaw H (P.targetTotalValue F)
        (totalPathCov S (fun i => F i ∘ P.encode)) Q := by
  obtain ⟨Q,hQ⟩ := totalPathCLT S (fun i => F i ∘ P.encode) hrev hH
    (fun i => (hf i).comp P.measurable_encode)
    (fun i => ⟨(bf i).choose, fun _ => (bf i).choose_spec _⟩)
  exact ⟨Q, (PathLimit.of_scheduled hQ).transfer hH P.measurePreserving_inputs
    (P.targetTotalValue_inputs_ae F hrev hf) (P.finiteJumpExpansion_targetTotal F hf hH)⟩

theorem targetTotal_bias_covariance (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ y, |F i y| ≤ C) :
    let X := fun n ζ t i => P.targetTotalAt t (F i) n ζ
    let D := fun (_ : ℝ) i => ∫ y, F i y ∂P.prior
    let C := totalPathCov S (fun i => F i ∘ P.encode)
    ScaleLimits P.targetLaw H D C X ∧
    ScaleLimits P.targetLaw H D C (fun n ζ => polygon H (n+2) (X n ζ)) := by
  intro X D C
  obtain ⟨Q,hQ⟩ := P.targetTotalPathCLT F hrev hH hf bf
  exact PathLimit.scale X D hQ fun i => ⟨0,le_rfl,fun s t => by simp [D]⟩

variable {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E}

/-- Both times in the covariance use the ordered target kernels, including
the initialization term at time zero. -/
theorem nativeTotalPathCLT (hrev : S.Reversible) (h : P.Realizes π z K) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ y, |F i y| ≤ C) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      PathLimit P.targetLaw H (P.targetTotalValue F) (P.nativeTotalPathCov F K) Q := by
  obtain ⟨Q,hQ⟩ := P.targetTotalPathCLT F hrev hH hf bf
  exact ⟨Q, hQ.congr_cov fun s t i j =>
    P.targetTotalCov_eq hrev h s.2.1 t.2.1 (hf i) (hf j)⟩

/-- Scaled bias and actual covariance converge uniformly on the closed
interval and its square for the raw totals and interpolated totals. -/
theorem nativeTotal_bias_covariance (hrev : S.Reversible) (h : P.Realizes π z K)
    (hH : 0 ≤ H) (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ y, |F i y| ≤ C) :
    let X := fun n ζ t i => P.targetTotalAt t (F i) n ζ
    let D := fun (_ : ℝ) i => ∫ y, F i y ∂P.prior
    ScaleLimits P.targetLaw H D (P.nativeTotalPathCov F K) X ∧
    ScaleLimits P.targetLaw H D (P.nativeTotalPathCov F K)
      (fun n ζ => polygon H (n+2) (X n ζ)) := by
  intro X D
  obtain ⟨Q,hQ⟩ := P.nativeTotalPathCLT F hrev h hH hf bf
  exact PathLimit.scale X D hQ fun i => ⟨0,le_rfl,fun s t => by simp [D]⟩

end ParticleReview.Conull.Presentation
