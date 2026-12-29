module

public import ParticleMeshFlow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Prediction and variation in a single historical count update

Use the next deterministic time with the old count as a common factor.
The resulting increment is affine in the birth indicator. The exponential
remainder estimate holds even when the historical count is large. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
namespace ParticleReview.Shrinking

private theorem decay_gap {z : ℝ} (hz : 0 ≤ z) :
    1 - exp (-z) ∈ Icc 0 z ∧ |1 - exp (-z) - z| ≤ z^2 := by
  have h₁ := Real.one_sub_le_exp_neg z
  have h₂ : 1+z ≤ exp z := (add_comm ..).le.trans (Real.add_one_le_exp _)
  have h₃ : (1+z)*exp (-z) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact h₂
  refine ⟨⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz)),by linarith⟩,?_⟩
  rw [abs_of_nonpos (by linarith only [h₁] : 1-exp (-z)-z ≤ 0)]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hz]

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω}

private theorem cond_affine (hm : m ≤ mΩ) {X Y I P : Ω → ℝ}
    (hx : Measurable[m] X) (hy : Measurable[m] Y) (bx : ∀ ω, |X ω| ≤ 1)
    (by' : ∀ ω, |Y ω| ≤ 1) (hi : Integrable I μ) (hp : μ[I | m] =ᵐ[μ] P)
    {Δ : Ω → ℂ} (he : ∀ ω, Δ ω = ((X ω - Y ω * I ω : ℝ) : ℂ)) :
    ∀ᵐ ω ∂μ, ‖μ[Δ | m] ω‖ = |X ω - Y ω * P ω| := by
  have hx' : Integrable X μ :=
    .of_bound (hx.mono hm le_rfl).aestronglyMeasurable 1 (ae_of_all _ bx)
  have hy' : Integrable (Y*I) μ :=
    hi.bdd_mul (hy.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ by')
  have hΔ : Δ = Complex.ofRealCLM ∘ (X - Y*I) := funext he
  rw [hΔ]
  filter_upwards [Complex.ofRealCLM.comp_condExp_comm (m := m) (hx'.sub hy'),
    condExp_sub hx' hy' m,condExp_mul_of_stronglyMeasurable_left (m := m)
      hy.stronglyMeasurable hy' hi,hp] with ω h h₁ h₂ h₃
  rw [← h,Function.comp_apply,h₁,Pi.sub_apply,
    condExp_of_stronglyMeasurable hm hx.stronglyMeasurable hx',h₂,Pi.mul_apply,h₃]
  exact Complex.norm_real _

theorem mesh_affine_step (hm : m ≤ mΩ) {A z I P : Ω → ℝ} {D : ℝ}
    (ha : Measurable[m] A) (hz : Measurable[m] z) (ba : ∀ ω, A ω ∈ Icc (0:ℝ) 1)
    (bz : ∀ ω, 0 ≤ z ω) (bd : D ∈ Icc (0:ℝ) 1)
    (hi : Integrable I μ) (bi : ∀ ω, 0 ≤ I ω) (hp : μ[I | m] =ᵐ[μ] P)
    {Δ : Ω → ℂ}
    (he : ∀ ω, Δ ω = ((A ω * (1-exp (-z ω)) - A ω*D*I ω : ℝ) : ℂ)) :
    (∀ ω, ‖Δ ω‖ ≤ z ω + I ω) ∧
    ∀ᵐ ω ∂μ, ∀ w : ℝ, ‖μ[Δ | m] ω‖ ≤ z ω ^ 2 + |z ω - D*w| + |P ω - w| := by
  let X := fun ω => A ω * (1-exp (-z ω))
  let Y := fun ω => A ω*D
  have bx (ω) : |X ω| ≤ 1-exp (-z ω) := by
    have h := (decay_gap (bz ω)).1.1
    unfold X
    rw [abs_of_nonneg (mul_nonneg (ba ω).1 h)]
    exact mul_le_of_le_one_left h (ba ω).2
  have by' (ω) : |Y ω| ≤ 1 := by
    unfold Y
    rw [abs_of_nonneg (mul_nonneg (ba ω).1 bd.1)]
    exact (mul_le_of_le_one_left bd.1 (ba ω).2).trans bd.2
  constructor
  · intro ω
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    apply (abs_sub ..).trans
    apply add_le_add ((bx ω).trans (decay_gap (bz ω)).1.2)
    rw [abs_mul,abs_of_nonneg (bi ω)]
    exact mul_le_of_le_one_left (bi ω) (by' ω)
  have hX : Measurable[m] X := ha.mul (measurable_const.sub hz.neg.exp)
  have hY : Measurable[m] Y := ha.mul_const _
  filter_upwards [cond_affine (mΩ := mΩ) hm hX hY (fun ω => (bx ω).trans
    (sub_le_self _ (exp_nonneg _))) by' hi hp he] with ω hω
  intro w
  rw [hω]
  have h := (abs_sub_le (1-exp (-z ω)) (z ω) (D*w)).trans
    (add_le_add (decay_gap (bz ω)).2 le_rfl)
  rw [show X ω - Y ω*P ω = A ω*(1-exp (-z ω) - D*w) - Y ω*(P ω-w) by
    unfold X Y; ring]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (ba ω).1]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (ba ω).2).trans h)
    (mul_le_of_le_one_left (abs_nonneg _) (by' ω))

end
end ParticleReview.Shrinking
