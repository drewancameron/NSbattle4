module

public import ParticleAdaptiveZeroPosterior
public import ParticleMenuLaw
import PosteriorStudentization
import InitialObservationCLT

/-! # A common posterior law under adaptive walk selection -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview
variable {d : ℕ} {f u : Point d → ℝ} {B C t : ℝ}

/-- A common scalar limit for each bounded mark yields the posterior
ratio limit on the same class of rules. The zero-denominator event has
vanishing probability because the prior mean is positive. -/
theorem adaptiveZeroPosteriorCLT_of_totals (M : Model d) (D : AdaptiveRule M → Prop)
    (htotal : ∀ {g : Point d → ℝ} {U : ℝ}, Measurable g → (∀ x, |g x| ≤ U) →
      ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, D A →
        ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
          {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
        TendstoInDistribution (fun n ω => Real.sqrt (population n) *
          (A.markedTotal n ω (K n ω) g - ∫ x, g x ∂M.prior))
          atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal))
    (hf : Measurable f) (hbf : ∀ x, |f x| ≤ B) (hmean : 0 < ∫ x, f x ∂M.prior)
    (hu : Measurable u) (hbu : ∀ x, |u x| ≤ C) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, D A →
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.zeroPosterior f u n ω (K n ω) -
          (∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior)))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  let z := ∫ x, f x ∂M.prior
  let c := (∫ x, f x * u x ∂M.prior) / z
  let F := fun x => f x * (u x - c) / z
  have hz : 0 < z := hmean
  have hB := (abs_nonneg _).trans (hbf 0)
  have hF : Measurable F := (hf.mul (hu.sub_const _)).div_const _
  have hb (x : Point d) : |F x| ≤ B * (C + |c|) / z := by
    rw [show F x = f x * (u x - c) / z from rfl, abs_div, abs_mul, abs_of_pos hz]
    exact div_le_div_of_nonneg_right (mul_le_mul (hbf x)
      ((abs_sub ..).trans (add_le_add_left (hbu x) _)) (abs_nonneg _) hB) hz.le
  have hzero : (∫ x, F x ∂M.prior) = 0 := by
    have hi : Integrable f M.prior := Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hbf)
    have hj : Integrable (fun x => f x * u x) M.prior :=
      Integrable.of_bound (hf.mul hu).aestronglyMeasurable (B * C) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hbf x) (hbu x) (abs_nonneg _) hB)
    simp only [F, mul_sub]
    rw [integral_div, integral_sub hj (hi.mul_const _), integral_mul_const]
    change ((_ - z * c) / z) = 0
    unfold c
    rw [mul_div_cancel₀ _ hz.ne', sub_self, zero_div]
  obtain ⟨V, hV, contrast⟩ := htotal hF hb
  obtain ⟨_, _, denominator⟩ := htotal hf hbf
  refine ⟨V, hV, ?_⟩
  intro A hA K hK hc
  have hd := PosteriorConsistent.of_clt (A.measurable_markedTotal_index hf K hK)
    (denominator A hA K hK hc)
  have hi := (PosteriorConsistent.const M z).mul (hd.inv hz.ne')
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2)
    (by fun_prop) (contrast A hA K hK hc) hi.meas hi.tends
  have he : z * (∫ x, f x ∂M.prior)⁻¹ = 1 := mul_inv_cancel₀ hz.ne'
  simp only [hzero, sub_zero, he, mul_one] at h
  apply tendstoInDistribution_of_row_perturbation h
    (fun n => ((A.measurable_zeroPosterior_index hf hu K hK n).sub_const _).const_mul _)
    (fun n => ((A.measurable_markedTotal_index hF K hK n).const_mul _).mul (hi.meas n))
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd.tends z hz)
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  by_cases hden : A.markedTotal n ω (K n ω) f = 0
  · change z ≤ |A.markedTotal n ω (K n ω) f - z|
    rw [hden, zero_sub, abs_neg, abs_of_pos hz]
  change ε ≤ ‖Real.sqrt (population n) * (A.zeroPosterior f u n ω (K n ω) - c) -
    Real.sqrt (population n) * A.markedTotal n ω (K n ω) F *
      (z * (A.markedTotal n ω (K n ω) f)⁻¹)‖ at hω
  rw [A.zeroPosterior_sub u c hz.ne' hden, ← mul_assoc, sub_self, norm_zero] at hω
  exact (hε.not_ge hω).elim

/-- Every rule following the same oracle has the same posterior limit
at a measurable index consistent for the specified clock value. -/
theorem menuPosteriorCLT (M : Model d) (O : MenuOracle M) {A₀ : AdaptiveRule M}
    (h₀ : A₀.Follows O) (ht : 0 ≤ t)
    (hf : Measurable f) (hbf : ∀ x, |f x| ≤ B) (hmean : 0 < ∫ x, f x ∂M.prior)
    (hu : Measurable u) (hbu : ∀ x, |u x| ≤ C) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A.Follows O →
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.zeroPosterior f u n ω (K n ω) -
          (∫ x, f x * u x ∂M.prior) / (∫ x, f x ∂M.prior)))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  exact adaptiveZeroPosteriorCLT_of_totals M (fun A => A.Follows O)
    (t := t) (fun hg hbg => menuTotalCLT M O h₀ ht hg hbg) hf hbf hmean hu hbu

end ParticleReview
