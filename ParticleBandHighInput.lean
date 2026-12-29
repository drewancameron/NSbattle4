module

public import ParticleBandHighBound
public import ParticleLateSmallNoise
import all ClockTaylorEnvelope

/-! # Inputs to the twelfth-moment bootstrap

One scale covers the initialization and the discounted innovations.
The positive, uncentered rank total has its own smaller scale. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ}

def NoiseBound (M : Model d) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ (n j : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
    Cap (runLaw M.toSamplerData n) (fun ω =>
      gridTotal (.gaussian M) (rankMark M a) n ω j) (D * (a + 1 / population n)) ∧
    ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a ≤ M.mass x → f x = 0) →
      Cap (runLaw M.toSamplerData n) (lateNoiseSup (.gaussian M) f n j)
        (D * Real.sqrt (a + 1 / population n)) ∧
      Cap (runLaw M.toSamplerData n) (fun ω => Real.sqrt (population n) *
        |gridTotal (.gaussian M) f n ω 0 - ∫ x, f x ∂M.prior|)
        (D * Real.sqrt (a + 1 / population n))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem twelfth (h : AEStronglyMeasurable X μ) :
    lpNorm X 12 μ ^ 12 = ∫ ω, ‖X ω‖ ^ 12 ∂μ := by
  simpa only [Nat.cast_ofNat] using lpNorm_pow_eq_integral_norm_pow (p := 12) (by decide) h

theorem Cap.tail [IsProbabilityMeasure μ] {A y : ℝ} (h : Cap μ X A) (hy : 0 < y) :
    μ.real {ω | y ≤ X ω} ≤ (A / y)^12 := by
  obtain ⟨U,hu,hb,hle⟩ := h
  have hi : Integrable (fun ω => ‖U ω‖ ^ 12) μ :=
    MemLp.integrable_norm_pow (p := 12) (by simpa using hu) (by decide)
  rw [div_pow,le_div_iff₀' (by positivity)]
  apply le_trans _ ((twelfth hu.aestronglyMeasurable).symm.le.trans
    (pow_le_pow_left₀ lpNorm_nonneg hb 12))
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun ω => pow_nonneg (norm_nonneg (U ω)) 12)) hi (y^12))
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
  exact fun ω hω => pow_le_pow_left₀ hy.le (le_trans hω ((hle ω).trans (le_abs_self _))) _

end ParticleReview.Shrinking.High
