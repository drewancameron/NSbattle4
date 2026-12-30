module

public import ParticleIntrinsicWeighted
public import ParticleIntrinsicEventual

/-! # Actual moments of the original ratio at either search

Assume the observed denominator is almost surely positive and its inverse
has a bounded eighth moment on all sufficiently large rows. The original
ratio then has the reported bias and variance limits at the uncapped
strict hit and at every finite search with deadlines eventually past the
crossing by a fixed margin. Neither a uniform score nor an upper bound on
the deadlines is used. The first rows may lack a second moment, so both
moment limits concern the tail of the sequence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Menu.Lift.Stopped
open Intrinsic
variable {d : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B U : ℝ}

/-- The eighth moment of the scaled centred numerator and the inverse
eighth moment of the denominator bound the fourth moment of the scaled
error of the original ratio on all sufficiently large rows. No tracking
condition on the selector enters. -/
theorem inverse_fourth (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π) (C : Selector E ι)
    (hi : ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      ∃ A : ℝ, ∀ᶠ n in atTop,
        let Z := fun ζ => D.targetTotal C n ζ (J n ζ) L
        (∀ᵐ ζ ∂targetLaw M π n, 0 < Z ζ) ∧
        Integrable (fun ζ => (Z ζ)⁻¹ ^ 8) (targetLaw M π n) ∧
        (∫ ζ, (Z ζ)⁻¹ ^ 8 ∂targetLaw M π n) ≤ A)
    (hu : Measurable u) (bu : ∀ y, |L y * u y| ≤ U) :
    let c := (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)
    let R := fun J : ∀ n, TargetNoise M E n → ℕ => ∃ A : ℝ, ∀ᶠ n in atTop,
      Integrable (fun ζ => |Real.sqrt (population n) *
        (D.targetPosterior C L u n ζ (J n ζ) - c)| ^ 4) (targetLaw M π n) ∧
      (∫ ζ, |Real.sqrt (population n) *
        (D.targetPosterior C L u n ζ (J n ζ) - c)| ^ 4 ∂targetLaw M π n) ≤ A
    R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
      R (fun n => D.deadlineIndex C L δ (H n) n) := by
  intro c R
  let g := fun y => L y * (u y - c) / 1
  have hg : Measurable g := (hL.mul (hu.sub_const _)).div_const _
  have bg (y : E) : |g y| ≤ U + B * |c| := by
    simp only [g,div_one,mul_sub]
    refine (abs_sub _ _).trans (add_le_add (bu y) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
  have hzero : (∫ y, g y ∂π) = 0 := by
    have hi : Integrable L π := .of_bound hL.aestronglyMeasurable B (ae_of_all _ hb)
    have hw : Integrable (fun y => L y * u y) π :=
      .of_bound (hL.mul hu).aestronglyMeasurable U (ae_of_all _ bu)
    simp only [g,div_one,mul_sub]
    rw [integral_sub hw (hi.mul_const _),integral_mul_const]
    unfold c
    rw [mul_div_cancel₀ _ hm.ne',sub_self]
  have young (x y : ℝ) : |x * y| ^ 4 ≤ |x| ^ 8 + y ^ 8 := by
    have hy : y ^ 8 = |y| ^ 8 := (Even.pow_abs (by decide) y).symm
    rw [abs_mul,mul_pow,hy]
    nlinarith [sq_nonneg (|x| ^ 4 - |y| ^ 4),
      mul_nonneg (pow_nonneg (abs_nonneg x) 4) (pow_nonneg (abs_nonneg y) 4)]
  have key (J : ∀ n, TargetNoise M E n → ℕ) (hJ : ∀ n, Measurable (J n))
      (hx : ∃ A : ℝ, ∀ n,
        Integrable (fun ζ => |Real.sqrt (population n) *
          D.targetTotal C n ζ (J n ζ) g| ^ 8) (targetLaw M π n) ∧
        (∫ ζ, |Real.sqrt (population n) *
          D.targetTotal C n ζ (J n ζ) g| ^ 8 ∂targetLaw M π n) ≤ A) : R J := by
    obtain ⟨A,hA⟩ := hx
    obtain ⟨A',hA'⟩ := hi J hJ
    refine ⟨A + A',?_⟩
    filter_upwards [hA'] with n hn
    obtain ⟨hpos,hint,hbd⟩ := hn
    let X := fun ζ => Real.sqrt (population n) * D.targetTotal C n ζ (J n ζ) g
    let Z := fun ζ => D.targetTotal C n ζ (J n ζ) L
    let F := fun ζ => |Real.sqrt (population n) *
      (D.targetPosterior C L u n ζ (J n ζ) - c)| ^ 4
    let G := (fun ζ => |X ζ| ^ 8) + fun ζ => (Z ζ)⁻¹ ^ 8
    have hG : Integrable G (targetLaw M π n) := (hA n).1.add hint
    have hle : ∀ᵐ ζ ∂targetLaw M π n, F ζ ≤ G ζ := by
      filter_upwards [hpos] with ζ hζ
      have hrat := D.targetPosterior_sub C L u c one_ne_zero
        (n := n) (ζ := ζ) (k := J n ζ) hζ.ne'
      rw [one_mul] at hrat
      change |Real.sqrt (population n) * (D.targetPosterior C L u n ζ (J n ζ) - c)| ^ 4 ≤
        |X ζ| ^ 8 + (Z ζ)⁻¹ ^ 8
      rw [hrat,← mul_assoc]
      exact young _ _
    have hF : Measurable F :=
      (continuous_abs.measurable.comp (((D.measurable_targetPosterior_index C hL hu
        (hJ n)).sub_const c).const_mul _)).pow_const 4
    have hiF : Integrable F (targetLaw M π n) := by
      apply hG.mono' hF.aestronglyMeasurable
      filter_upwards [hle] with ζ hζ
      rw [Real.norm_of_nonneg (show 0 ≤ F ζ by unfold F; positivity)]
      exact hζ
    refine ⟨hiF,(integral_mono_ae hiF hG hle).trans ?_⟩
    unfold G X Z
    rw [integral_add' (hA n).1 hint]
    exact add_le_add (hA n).2 hbd
  obtain ⟨x₁,x₂⟩ := h.scaled_totals hL h0 hb hδ C hg bg 8 (by decide)
  refine ⟨key _ (fun n => D.measurable_targetIndex C hL δ n)
    (by simpa only [hzero,sub_zero] using x₁),fun H hH =>
    key _ (fun n => D.measurable_deadlineIndex C hL δ (H n) n)
      (by simpa only [hzero,sub_zero] using x₂ H hH)⟩

/-- One variance for the original ratio at the uncapped search and at
every admissible finite search, with actual scaled bias and variance. The
inverse moment hypothesis is the only control of the observed denominator. -/
theorem weighted_inverse (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π)
    (hi : ∀ C : Selector E ι, ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      ∃ A : ℝ, ∀ᶠ n in atTop,
        let Z := fun ζ => D.targetTotal C n ζ (J n ζ) L
        (∀ᵐ ζ ∂targetLaw M π n, 0 < Z ζ) ∧
        Integrable (fun ζ => (Z ζ)⁻¹ ^ 8) (targetLaw M π n) ∧
        (∫ ζ, (Z ζ)⁻¹ ^ 8 ∂targetLaw M π n) ≤ A)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |L y * u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
        Mix.Report (targetLaw M π) (fun n ζ => D.targetPosterior C L u n ζ (J n ζ))
          ((∫ y, L y * u y ∂π) / (∫ y, L y ∂π)) V
      R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.deadlineIndex C L δ (H n) n) := by
  obtain ⟨V,hV,both⟩ := h.weighted_posterior hL h0 hb hδ hm hu bu
  obtain ⟨_,bu⟩ := bu
  refine ⟨V,hV,fun C hC => ?_⟩
  obtain ⟨w₁,w₂⟩ := both C hC
  obtain ⟨b₁,b₂⟩ := h.inverse_fourth hL h0 hb hδ hm C (hi C) hu bu
  exact ⟨eventual_report hV (fun n => D.measurable_targetPosterior_index C hL hu
    (D.measurable_targetIndex C hL δ n)) w₁ b₁,fun H hH =>
    eventual_report hV (fun n => D.measurable_targetPosterior_index C hL hu
      (D.measurable_deadlineIndex C hL δ (H n) n)) (w₂ H hH) (b₂ H hH)⟩

end ParticleReview.Menu.Lift.Stopped
