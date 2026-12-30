module

public import ParticleMixRare
public import ParticleMenuStop
public import ParticleMenuDeadline

/-! # Actual moments under a finite search

On a miss the finite algorithm reports at the last completed event.
The same variance works for the uncapped rule and every deterministic
sequence of deadlines eventually separated from the crossing. No bound
on the growth of these deadlines is required. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B U : ℝ}

namespace Stopped
variable (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ)
include h hL h0 hb hδ

/-- No tracking condition is needed for the probability of a missed deadline. -/
theorem miss_rate (C : Selector E ι) {H : ℕ → ℝ}
    (hH : ∃ b > t, ∀ᶠ n in atTop, b ≤ H n) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | D.deadlineMiss C L δ (H n) n ζ}) atTop (𝓝 0) := by
  obtain ⟨b,htb,he⟩ := hH
  have hz : Measurable z := D.rank_eq (i 0) ▸ (D.presentation (i 0)).measurable_rank
  have hu := D.deadline_miss_rate C hL h0 hb hδ h.positive
    (by rw [D.gap_eq hz hL,h.crossing])
    (fun s hs hst => by rw [D.gap_eq hz hL]; exact h.before s hs hst)
    (fun s hts => by rw [D.gap_eq hz hL]; exact h.after s hts) htb p
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by unfold population; positivity) measureReal_nonneg) ?_ hu
  filter_upwards [he] with n hn
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity)
  intro ζ hζ k hk hkb
  exact hζ k hk (hkb.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hn
    (by unfold population; positivity))))

/-- A bounded report can use the forced index and retain the same actual moments. -/
theorem force (C : Selector E ι) {c V : ℝ} (G : ∀ n, TargetNoise M E n → ℕ → ℝ)
    (hG : ∀ n (J : TargetNoise M E n → ℕ), Measurable J →
      Measurable (fun ζ => G n ζ (J ζ)))
    (bG : ∀ n, ∀ ω, D.Agreement C n ω → ∀ k, |G n (D.inputs n ω) k| ≤ U)
    (hR : Mix.Report (targetLaw M π) (fun n ζ => G n ζ (D.targetIndex C L δ n ζ)) c V)
    {H : ℕ → ℝ} (hH : ∃ b > t, ∀ᶠ n in atTop, b ≤ H n) :
    Mix.Report (targetLaw M π) (fun n ζ => G n ζ (D.deadlineIndex C L δ (H n) n ζ)) c V := by
  have bound (n) (J : TargetNoise M E n → ℕ) (hJ : Measurable J) :
      ∀ᵐ ζ ∂targetLaw M π n, |G n ζ (J ζ)| ≤ U := by
    have hp := D.measurePreserving_inputs n
    have hm : MeasurableSet {ζ | |G n ζ (J ζ)| ≤ U} :=
      measurableSet_le (continuous_abs.measurable.comp (hG n J hJ)) measurable_const
    rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable hm).mpr
    exact (D.agreement_ae C n).mono fun ω hω => bG n ω hω _
  refine hR.transfer (fun n => hG n _ (D.measurable_deadlineIndex C hL δ (H n) n))
    (fun n => bound n _ (D.measurable_targetIndex C hL δ n))
    (fun n => bound n _ (D.measurable_deadlineIndex C hL δ (H n) n)) ?_
  have hu := h.miss_rate hL h0 hb hδ C hH 1
  simp only [pow_one] at hu
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity)) hu
  intro ζ hζ
  by_contra hm
  exact hζ (congrArg (G _ ζ) (D.deadlineIndex_of_hit C hm).symm)

theorem total_deadline (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
        Mix.Report (targetLaw M π) (fun n ζ => D.targetTotal C n ζ (J n ζ) u) (∫ y, u y ∂π) V
      R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.deadlineIndex C L δ (H n) n) := by
  obtain ⟨V,hV,both⟩ := h.total hu bu
  obtain ⟨U,bu⟩ := bu
  refine ⟨V,hV,fun C hC => ⟨both C hC,fun _ hH => ?_⟩⟩
  refine h.force hL h0 hb hδ C (U := U) (fun n ζ k => D.targetTotal C n ζ k u)
    (fun _ _ hJ => D.measurable_targetTotal_index C hu hJ) ?_ (both C hC) hH
  intro n ω hω k
  rw [hω.total]
  exact (D.rule C).abs_markedTotal_le n ω k (fun _ => bu _)

theorem posterior_deadline (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
        Mix.Report (targetLaw M π) (fun n ζ => D.targetPosterior C L u n ζ (J n ζ))
          ((∫ y, L y * u y ∂π) / (∫ y, L y ∂π)) V
      R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.deadlineIndex C L δ (H n) n) := by
  obtain ⟨V,hV,both⟩ := h.posterior hu bu
  obtain ⟨U,bu⟩ := bu
  refine ⟨V,hV,fun C hC => ⟨both C hC,fun _ hH => ?_⟩⟩
  refine h.force hL h0 hb hδ C (U := U) (D.targetPosterior C L u)
    (fun _ _ hJ => D.measurable_targetPosterior_index C hL hu hJ) ?_ (both C hC) hH
  intro n ω hω k
  rw [hω.posterior]
  exact (D.rule C).abs_zeroPosterior_le (fun _ => h0 _) (fun _ => bu _) n ω k

end Stopped
end ParticleReview.Menu.Lift
