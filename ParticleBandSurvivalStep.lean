module

public import ParticleOccupancyContinue
public import ParticleOccupancyReciprocalCount
import ConditionalBirth

/-! # One-step geometric survival for a moving Borel target

The prediction is conditional on the order of deletion. Only the
history before the new survivor index and attempt draws is used.
The error from the conditional probability estimate is multiplied
by the probability of the prefix itself. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n i : ℕ} {A : Set (Point d)}

/-- Absence through the next replacement is equivalent to absence so
far and absence of the new birth. This includes a birth at a tied site. -/
theorem occupancyMissed_step :
    occupancyMissed M A n (i+1) = occupancyMissed M A n i \
      {ω | birth M.toSamplerData n ω (i+1) ∈ A} := by
  ext ω
  refine ⟨fun h => ⟨fun l hl => h l (hl.trans (Nat.le_succ i)),?_⟩,
    fun h => occupancyMissed_succ M h.1 h.2⟩
  have he := h (i+1) le_rfl (victim M.toSamplerData (live M.toSamplerData n ω i) (ω.2 i).1)
  rw [live,Function.update_self] at he
  exact he

/-- Geometric survival for one birth, with an arbitrary prefix event
on which no visit has occurred. -/
theorem band_survival_step {E : Set (Noise M.toSamplerData n)} {x e : ℝ}
    (hA : MeasurableSet A) (hE : MeasurableSet[deletionSigma M.toSamplerData n i] E)
    (hm : E ⊆ occupancyMissed M A n i)
    (hpred : ∀ ω ∈ E, |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω i)
      (ω.2 i).1 (A.indicator (fun _ => (1:ℝ))) - x| ≤ e) :
    let μ := runLaw M.toSamplerData n
    |μ.real (E ∩ occupancyMissed M A n (i+1)) - (1-x) * μ.real E| ≤ e * μ.real E := by
  intro μ
  let D := M.toSamplerData
  let F := {ω : Noise D n | birth D n ω (i+1) ∈ A}
  let f := A.indicator (fun _ => (1:ℝ))
  let g (ω : Noise D n) := f (birth D n ω (i+1))

  have hG := (deletionSigma_le_completed_succ D n i).trans ((completedFiltration D n).le _)
  have hF : MeasurableSet F := measurable_birth D n _ hA
  have hf : Measurable f := measurable_const.indicator hA
  have bf := mode_indicator_bound A
  have hi : Integrable g μ := (borelBirthLaw D n i _ hf ⟨1,bf⟩).2.1
  have he : μ.real (E ∩ F) = ∫ ω in E, μ[g | deletionSigma D n i] ω ∂μ := by
    rw [← integral_indicator_one ((hG _ hE).inter hF),← Set.indicator_indicator,
      integral_indicator (hG _ hE),setIntegral_condExp hG hi hE]
    rfl
  have hbound : ∀ᵐ ω ∂μ.restrict E, |μ[g | deletionSigma D n i] ω - x| ≤ e := by
    filter_upwards [ae_restrict_of_ae (condExp_birth D n i _ hf ⟨1,bf⟩),
      ae_restrict_mem (hG _ hE)] with ω hω hw
    exact hω.symm ▸ hpred ω hw
  have hb : |μ.real (E ∩ F) - x * μ.real E| ≤ e * μ.real E := by
    rw [he,mul_comm x,← smul_eq_mul,← setIntegral_const,← integral_sub
      integrable_condExp.integrableOn (integrable_const _),← Real.norm_eq_abs,mul_comm e,
      ← smul_eq_mul,← setIntegral_const]
    apply norm_integral_le_of_norm_le (integrable_const _)
    exact hbound
  have hs : E ∩ occupancyMissed M A n (i+1) = E \ F := by
    rw [occupancyMissed_step]
    ext ω
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hm h.1,h.2⟩⟩
  rw [hs,show μ.real (E \ F) - (1-x) * μ.real E = -(μ.real (E ∩ F) - x * μ.real E) by
    linarith only [measureReal_inter_add_sdiff (μ := μ) (s := E) hF],abs_neg]
  exact hb

end ParticleReview.Shrinking
