module

public import ParticleIntrinsicCap
public import ParticleIntrinsicMoments

/-! # Uniform fourth moments for population-clipped posterior reports

Only the score and its product with the mark need uniform bounds.
The denominator's twelfth moment covers small realised evidence,
including the zero fallback, at either stopping rule.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Menu.Lift.Stopped
open ParticleReview.Intrinsic

variable {d : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B U : ℝ}

theorem capped_fourth (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π) (C : Selector E ι)
    (hu : Measurable u) (bu : ∀ y, |L y * u y| ≤ U) :
    let R := fun J : ∀ n, TargetNoise M E n → ℕ => ∃ K : ℝ, ∀ n,
      (∫ ζ, |Real.sqrt (population n) * (cap n (D.targetPosterior C L u n ζ (J n ζ)) -
        (∫ y, L y * u y ∂π) / (∫ y, L y ∂π))| ^ 4 ∂targetLaw M π n) ≤ K
    R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
      R (fun n => D.deadlineIndex C L δ (H n) n) := by
  intro R
  let V (y : E) := L y * u y
  let c := (∫ y, V y ∂π) / (∫ y, L y ∂π)
  have hc : (∫ y, L y ∂π) * c = ∫ y, V y ∂π := mul_div_cancel₀ _ hm.ne'
  obtain ⟨K',hK,hcap⟩ := cap_bound c hm
  let T (J : ∀ n, TargetNoise M E n → ℕ) (v : E → ℝ) (p : ℕ) (n : ℕ)
      (ζ : TargetNoise M E n) := |Real.sqrt (population n) *
        (D.targetTotal C n ζ (J n ζ) v - ∫ y, v y ∂π)| ^ p
  let Bound (J : ∀ n, TargetNoise M E n → ℕ) (v : E → ℝ) (p : ℕ) :=
    ∃ A : ℝ, ∀ n, Integrable (T J v p n) (targetLaw M π n) ∧
      (∫ ζ, T J v p n ζ ∂targetLaw M π n) ≤ A
  have go (J : ∀ n, TargetNoise M E n → ℕ) (hJ : ∀ n, Measurable (J n))
      (hx : Bound J V 4) (hy : Bound J L 4) (hz : Bound J L 12) : R J := by
    obtain ⟨A,hA⟩ := hx
    obtain ⟨B',hB⟩ := hy
    obtain ⟨D',hD⟩ := hz
    refine ⟨K' * (1 + A + B' + D'),fun n => ?_⟩
    let F (ζ : TargetNoise M E n) :=
      |Real.sqrt (population n) * (cap n (D.targetPosterior C L u n ζ (J n ζ)) - c)| ^ 4
    let G := (fun _ : TargetNoise M E n => (1:ℝ)) + T J V 4 n + T J L 4 n + T J L 12 n
    have hG : Integrable G (targetLaw M π n) :=
      (((integrable_const _).add (hA n).1).add (hB n).1).add (hD n).1
    have hle (ζ) : F ζ ≤ K' * G ζ := by
      have hh := hcap n (D.targetTotal C n ζ (J n ζ) V) (D.targetTotal C n ζ (J n ζ) L)
      rw [hc] at hh
      exact hh
    have hf : Measurable F := by
      have hu' := (cap_measurable n).comp (D.measurable_targetPosterior_index C hL hu (hJ n))
      exact (continuous_abs.measurable.comp ((hu'.sub_const c).const_mul _)).pow_const 4
    have hi : Integrable F (targetLaw M π n) := by
      refine (hG.const_mul K').mono' hf.aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ F ζ by unfold F; positivity)]
      exact hle ζ
    refine (integral_mono hi (hG.const_mul K') hle).trans ?_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hK
    unfold G
    rw [integral_add' (((integrable_const _).add (hA n).1).add (hB n).1) (hD n).1,
      integral_add' ((integrable_const _).add (hA n).1) (hB n).1,
      integral_add' (integrable_const _) (hA n).1,integral_const,probReal_univ,one_smul]
    exact add_le_add (add_le_add (add_le_add le_rfl (hA n).2) (hB n).2) (hD n).2
  obtain ⟨hx,fx⟩ := h.scaled_totals hL h0 hb hδ C (hL.mul hu) bu 4 (by decide)
  obtain ⟨hy,fy⟩ := h.scaled_totals hL h0 hb hδ C hL hb 4 (by decide)
  obtain ⟨hz,fz⟩ := h.scaled_totals hL h0 hb hδ C hL hb 12 (by decide)
  exact ⟨go _ (D.measurable_targetIndex C hL δ) hx hy hz,fun H hH =>
    go _ (fun n => D.measurable_deadlineIndex C hL δ (H n) n)
      (fx H hH) (fy H hH) (fz H hH)⟩

end ParticleReview.Menu.Lift.Stopped
