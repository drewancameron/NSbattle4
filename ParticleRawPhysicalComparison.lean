module

public import ParticleRawComparison

/-! # Mass and clock companions of both raw Gaussian samplers -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

theorem AdaptiveRule.PrefixAgreement.unitCutValue {n : ℕ} {S : AdaptiveRule M}
    {ω : Noise M.toSamplerData n} (h : A.PrefixAgreement S ω (completed n H))
    (t : ℝ) (ht : t ∈ Icc 0 H) :
    A.unitCutValue n ω t = S.unitCutValue n ω t := by
  simp only [AdaptiveRule.unitCutValue, AdaptiveRule.centeredRecord, h.recordAt t ht]

variable (hκ : 0 < κ) (hH : 0 ≤ H) (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
include hκ hH hA

/-- G5.44 with the negative projection coefficient for the physical mass. -/
theorem raw_massComparison (h : CutoffKind) :
    UniformRowL2 M H (A.massResidual h) := by
  let F : Fin 2 → PhysicalTest d := ![.mass h, .recordCut (.unitCut d)]
  refine raw_uniform_comparison hκ hH hA (fun S => S.massResidual h)
    (fun n => (A.massResidual_sup h n hH).1)
    (fun hc hC S hS => S.massComparison κ hc hC hS hH h) ?_ F (by norm_num : (0:ℝ) ≤ 2) ?_
  · intro S n ω he t
    simp only [AdaptiveRule.massResidual,AdaptiveRule.scaledMass,
      he.cutoffAt h t t.2,he.unitCutValue t t.2]
  · intro n ω t
    let W := A.physicalValue F n ω t
    have h₁ : |A.scaledMass h n ω t| ≤ ‖W‖ := norm_le_pi_norm W 0
    have h₂ : |A.unitCutValue n ω t| ≤ ‖W‖ := norm_le_pi_norm W 1
    have hr : r t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (show 0 < r t from exp_pos _)]
    have h₃ := (mul_le_of_le_one_left (abs_nonneg _) hr).trans h₂
    change _ ≤ 2 * (‖W‖ + 1)
    linarith

/-- G5.51 with the positive projection coefficient for the log clock. -/
theorem raw_clockComparison (h : CutoffKind) :
    UniformRowL2 M H (A.clockResidual h) := by
  let F : Fin 2 → PhysicalTest d := ![.logClock h, .recordCut (.unitCut d)]
  refine raw_uniform_comparison hκ hH hA (fun S => S.clockResidual h)
    (fun n => (A.clockResidual_sup h n hH).1)
    (fun hc hC S hS => S.logClockComparison κ hc hC hS hH h) ?_ F (by norm_num : (0:ℝ) ≤ 2) ?_
  · intro S n ω he t
    simp only [AdaptiveRule.clockResidual,AdaptiveRule.scaledLogClock,
      he.cutoffAt h t t.2,he.unitCutValue t t.2]
  · intro n ω t
    let W := A.physicalValue F n ω t
    have h₁ : |A.scaledLogClock h n ω t| ≤ ‖W‖ := norm_le_pi_norm W 0
    have h₂ : |A.unitCutValue n ω t| ≤ ‖W‖ := norm_le_pi_norm W 1
    exact (abs_sub ..).trans ((add_le_add h₁ h₂).trans (by change _ ≤ 2 * (‖W‖ + 1); linarith))

end ParticleReview
