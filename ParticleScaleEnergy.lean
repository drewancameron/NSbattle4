module

public import ParticleScaleKernel
import FluidTrim

/-! # Target B. Lower bound for the quadratic form of a censored walk

The accepted part pairs two different arguments of a signed test.
Only its integral over the live prior is assumed nonnegative.
The rejection term is diagonal and uses the actual acceptance probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview
variable {d : ℕ} (M : Model d) (σ s : ℝ)

private theorem acceptance_bb :
    BB (fun p : Point d × Point d => massAcceptance M (r s) p.1 (p.1+p.2)) := by
  have hy : Measurable (fun p : Point d × Point d => p.1+p.2) := measurable_fst.add measurable_snd
  have hp := M.p_smooth.continuous.measurable
  refine ⟨Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
    (measurable_const.min ((hp.comp hy).div (hp.comp measurable_fst))) measurable_const,
    1,fun p => ?_⟩
  have h := massAcceptance_mem_Icc M (r s) p.1 (p.1+p.2)
  rw [abs_of_nonneg h.1]
  exact h.2

private theorem energy_int {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsFiniteMeasure μ] {f : A → ℝ} (hf : BB f) : Integrable f μ :=
  .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)

section
variable (Q : Measure (Point d)) [IsProbabilityMeasure Q]

set_option maxHeartbeats 600000 in
/-- Split a single censored proposal into its diagonal and accepted terms. -/
theorem randomWalkStep_energy (f : Point d → ℝ) (hf : BB f) (x : Point d) :
    f x * refreshStep M (randomWalkKernel M Q) (r s) f x -
      (1 - ∫ z, massAcceptance M (r s) x (x+z) ∂Q) * (f x * f x) =
    ∫ z, massAcceptance M (r s) x (x+z) * (f x * f (x+z)) ∂Q := by
  let α z := massAcceptance M (r s) x (x+z)
  have hm : BB α := by
    have hm' := (acceptance_bb M s).comp (show Measurable (fun z : Point d => (x,z)) from
      measurable_const.prodMk measurable_id)
    exact hm'
  have hi := energy_int Q (hm.mul ((BB.const (f x)).mul (hf.comp
    (show Measurable (fun z : Point d => x+z) from measurable_const.add measurable_id))))
  have hj := energy_int Q (((BB.const 1).sub hm).mul (BB.const (f x * f x)))
  have he : (fun z => f x * attemptPayoff M (r s) f (x,z)) =
      (fun z => α z * (f x * f (x+z)) + (1-α z)*(f x*f x)) := by
    funext z
    simp only [attemptPayoff,α]
    ring
  obtain ⟨C,hC⟩ := hf.bound
  rw [refreshStep_randomWalkKernel M _ _ f hf.meas hC,
    ← integral_const_mul,he,integral_add hi hj,integral_mul_const,
    integral_sub (integrable_const _) (energy_int Q hm),integral_const,probReal_univ,one_smul]
  exact add_sub_cancel_right _ _

/-- Holding probability at least δ inside the live set yields a quadratic
lower bound when the accepted integral is nonnegative for signed tests. -/
theorem randomWalkStep_lower {δ : ℝ}
    (hr : ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂Q)
    (ha : ∀ h : Point d → ℝ, BB h → 0 ≤ ∫ x in {x | M.mass x < r s},
      ∫ z, massAcceptance M (r s) x (x+z) * (h x * h (x+z)) ∂Q ∂M.prior)
    (f : Point d → ℝ) (hf : BB f) :
    δ * fluidLiveMean M s (fun x => f x * f x) ≤
      fluidLiveMean M s (fun x => f x * refreshStep M (randomWalkKernel M Q) (r s) f x) := by
  let A := {x | M.mass x < r s}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  let μ := M.prior.restrict A
  let K := refreshStep M (randomWalkKernel M Q) (r s) f
  have hK : BB K := ⟨measurable_refreshStep M _ _ hf.meas,_,
    abs_refreshStep_le M _ _ hf.bound.choose_spec⟩
  have hi := energy_int μ (hf.mul hK)
  have hj := energy_int μ (((BB.const 1).sub ((acceptance_bb M s).integral Q)).mul (hf.mul hf))
  have he := ha f hf
  simp_rw [← randomWalkStep_energy M s Q f hf] at he
  rw [integral_sub hi hj,sub_nonneg] at he
  rw [fluidLiveMean_eq_setIntegral,fluidLiveMean_eq_setIntegral,← mul_div_assoc,
    div_le_div_iff_of_pos_right (show 0 < r s from Real.exp_pos _),← integral_const_mul]
  exact le_trans (setIntegral_mono_on ((energy_int μ (hf.mul hf)).const_mul δ) hj hA
    (fun x hx => mul_le_mul_of_nonneg_right (hr x hx) (mul_self_nonneg _))) he

end

/-- Split a single censored proposal into its diagonal and accepted terms. -/
theorem scaleStep_energy (f : Point d → ℝ) (hf : BB f) (x : Point d) :
    f x * refreshStep M (scaleKernel M σ s) (r s) f x -
      (1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s) * (f x * f x) =
    ∫ z, massAcceptance M (r s) x (x+z) * (f x * f (x+z)) ∂scaleNormal d σ s :=
  randomWalkStep_energy M s (scaleNormal d σ s) f hf x

/-- Holding probability at least δ inside the live set yields a quadratic
lower bound when the accepted integral is nonnegative for signed tests. -/
theorem scaleStep_lower {δ : ℝ}
    (hr : ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂scaleNormal d σ s)
    (ha : ∀ h : Point d → ℝ, BB h → 0 ≤ ∫ x in {x | M.mass x < r s},
      ∫ z, massAcceptance M (r s) x (x+z) * (h x * h (x+z)) ∂scaleNormal d σ s ∂M.prior)
    (f : Point d → ℝ) (hf : BB f) :
    δ * fluidLiveMean M s (fun x => f x * f x) ≤
      fluidLiveMean M s (fun x => f x * refreshStep M (scaleKernel M σ s) (r s) f x) :=
  randomWalkStep_lower M s (scaleNormal d σ s) hr ha f hf

end ParticleReview
