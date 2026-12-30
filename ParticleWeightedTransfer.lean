module

public import ParticleWeightedLimit
public import ParticleMixDeadline

/-! # One variance for stopped totals from centred approximations

The bounded approximants preserve the prior integral. Their errors need
control only at the uncapped search, separately for each eligible selector.
The variance limit is identified on one eligible row family. The other
selectors inherit it from the common bounded laws, and finite deadlines
inherit it from agreement outside the miss event. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Menu.Lift
open Intrinsic

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type} [MeasurableSpace ι]
    {M : Model d} {π : Measure E} {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K}

theorem targetTotal_sub (D : Lift M π z K) (C : Selector E ι)
    (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) (f g : E → ℝ) :
    D.targetTotal C n ζ j (f - g) = D.targetTotal C n ζ j f - D.targetTotal C n ζ j g := by
  simp only [targetTotal,targetDeadSum,targetLiveMean,Pi.sub_apply,mul_sub,
    Finset.sum_sub_distrib,sub_div]
  ring

namespace Stopped
variable [MeasurableEq E] [IsProbabilityMeasure π] [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B : ℝ}
    (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hq : ∃ C, Q C)
    (hu : Measurable u) (v : ℕ → E → ℝ) (hv : ∀ k, Measurable (v k))
    (bv : ∀ k, ∃ U : ℝ, ∀ y, |v k y| ≤ U)
    (hm : ∀ k, (∫ y, v k y ∂π) = ∫ y, u y ∂π)
    (he : ∀ C, Q C → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      (targetLaw M π n).real {ζ | ε ≤ |Real.sqrt (population n) *
        D.targetTotal C n ζ (D.targetIndex C L δ n ζ) (u - v k)|} ≤ η)

include h hL h0 hb hδ hq hu hv bv hm he

/-- The common Gaussian variance is the limit of the bounded report
variances. The latter are also limits of the actual scaled variances
for each fixed approximation. -/
theorem total_approximation_limits :
    ∃ V : ℝ, 0 ≤ V ∧
      (∃ W : ℕ → ℝ, (∀ k, 0 ≤ W k) ∧ Tendsto W atTop (𝓝 V) ∧
        ∀ k C, Q C → Mix.Report (targetLaw M π)
          (fun n ζ => D.targetTotal C n ζ (D.targetIndex C L δ n ζ) (v k))
          (∫ y, u y ∂π) (W k)) ∧
      ∀ C, Q C →
        let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
          TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
            (D.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π))
            atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal)
        R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.deadlineIndex C L δ (H n) n) := by
  choose W hw reports using fun k => h.total (hv k) (bv k)
  let X (C : Selector E ι) (f : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) :=
    Real.sqrt (population n) * (D.targetTotal C n ζ (D.targetIndex C L δ n ζ) f - ∫ y, u y ∂π)
  have hx (C : Selector E ι) (n : ℕ) : Measurable (X C u n) :=
    ((D.measurable_targetTotal_index C hu ((h.first C).1 n)).sub_const _).const_mul _
  have hy (C) (hC : Q C) (k) :
      TendstoInDistribution (X C (v k)) atTop id (targetLaw M π)
        (gaussianReal 0 (W k).toNNReal) := by
    simpa only [hm k] using (reports k C hC).2.1
  have hc (C) (hC : Q C) : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        (targetLaw M π n).real {ζ | ε ≤ |X C u n ζ - X C (v k) n ζ|} ≤ η := by
    intro ε hε η hη
    simpa only [X,← mul_sub,sub_sub_sub_cancel_right,targetTotal_sub]
      using he C hC ε hε η hη
  obtain ⟨C₀,h₀⟩ := hq
  obtain ⟨V,hV,hl,_⟩ := gaussian_approximation (hx C₀) hw (hy C₀ h₀) (hc C₀ h₀)
  refine ⟨V,hV,⟨W,hw,hl,fun k C hC => ?_⟩,fun C hC => ?_⟩
  · rw [← hm k]
    exact reports k C hC
  · have hwk := gaussian_approximation_of_tendsto (hx C) hw (hy C hC) (hc C hC) hl
    refine ⟨hwk,fun H hH => ?_⟩
    have hp := h.miss_rate hL h0 hb hδ C hH 0
    simp only [pow_zero,one_mul] at hp
    refine tendstoInDistribution_of_agreement hwk
      (fun n => ((D.measurable_targetTotal_index C hu
        (D.measurable_deadlineIndex C hL δ (H n) n)).sub_const _).const_mul _)
      (fun n => D.measurableSet_deadlineMiss C hL δ (H n) n) hp fun n => ?_
    refine ae_of_all _ fun ζ hhit => ?_
    simp only [X,D.deadlineIndex_of_hit C hhit]

/-- The original total at the first strict hit and every admissible
deadline has one weak Gaussian limit for all eligible selectors. -/
theorem total_approximation :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
          (D.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π))
          atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal)
      R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.deadlineIndex C L δ (H n) n) := by
  obtain ⟨V,hV,_,both⟩ := h.total_approximation_limits hL h0 hb hδ hq hu v hv bv hm he
  exact ⟨V,hV,both⟩

end Stopped
end ParticleReview.Menu.Lift
