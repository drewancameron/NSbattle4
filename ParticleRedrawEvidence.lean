module

public import ParticleRedrawArea
public import ParticleRedrawRow

/-! # Strict upward bias of infinite geometric evidence

Two labels start from the prior. Weight the likelihood at deletion
j+1 by 2⁻⁽ʲ⁺¹⁾. For each fixed likelihood level the weighted indicator
sum is the discount at its first strict crossing, almost surely. The
exceptional event may vary with the level. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling NestedSampling.RefreshSchedule
namespace ParticleReview
variable {d : ℕ} (M : Model d)

def redrawLikelihoods (ω : Noise M.toSamplerData 0) (j : ℕ) :=
  M.likelihood ((priorRedraw M).deleted 0 ω (j+1))

/-- Infinite geometric weights, with no stopping or live remainder. -/
def redrawEvidence (ω : Noise M.toSamplerData 0) := geometricEvidence (redrawLikelihoods M ω)

theorem redrawEvidence_eq (ω : Noise M.toSamplerData 0) :
    redrawEvidence M ω = ∑' j : ℕ, (1/2:ℝ)^(j+1) *
      M.likelihood ((priorRedraw M).deleted 0 ω (j+1)) := rfl

private theorem measurable_redrawLikelihoods (j : ℕ) : Measurable (fun ω => redrawLikelihoods M ω j) :=
  (show Measurable M.likelihood from M.toSamplerData.likelihood_measurable).comp
    ((priorRedraw M).measurable_deleted 0 (j+1))

private theorem redrawLikelihoods_mem (ω : Noise M.toSamplerData 0) (j : ℕ) :
    redrawLikelihoods M ω j ∈ Icc (0:ℝ) 1 :=
  ⟨(M.likelihood_pos _).le,M.likelihood_le_one _⟩

theorem integrable_redrawEvidence : Integrable (redrawEvidence M) (runLaw M.toSamplerData 0) :=
  integrable_geometricEvidence _ _ (measurable_redrawLikelihoods M) (redrawLikelihoods_mem M)

theorem redrawEvidence_layer (hT : M.T = 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    (∫ ω, geometricTail (redrawLikelihoods M ω) u ∂runLaw M.toSamplerData 0) -
      redrawMass M u = redrawBias (redrawMass M u) := by
  have ha := redrawMass_mem M hu
  rw [← (redrawHit_bias M hT ha).1]
  congr 1
  apply integral_congr_ae
  filter_upwards [redrawHit_finite M hT ha] with ω hω
  apply geometricTail_eq
  intro j
  rw [redrawLikelihoods,redrawMass_iff M hu,(priorRedraw M).mass_deleted_succ,← not_le,
    ← lt_redrawHit_iff M _ ω hω,not_lt]

/-- The excess is exactly the integral of the fixed-threshold bias.
The bias is integrable in the level. See `integrable_redrawEvidence`
for integrability on the physical row. -/
theorem redrawEvidence_excess (hT : M.T = 1) :
    (∫ ω, redrawEvidence M ω ∂runLaw M.toSamplerData 0) - M.evidence =
        (∫ u in Ioo (0:ℝ) 1, redrawBias (redrawMass M u)) ∧
      IntegrableOn (fun u => redrawBias (redrawMass M u)) (Ioo (0:ℝ) 1) := by
  have hi := integrable_geometricTail_mean (runLaw M.toSamplerData 0)
    (redrawLikelihoods M) (measurable_redrawLikelihoods M)
  have hj := integrable_redrawMass M
  constructor
  · unfold redrawEvidence
    rw [geometricEvidence_integral _ (measurable_redrawLikelihoods M) (redrawLikelihoods_mem M),
      ← redrawMass_integral M,← integral_sub hi hj]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ hu => redrawEvidence_layer M hT hu)
  · exact (hi.sub hj).congr_fun (fun _ hu => redrawEvidence_layer M hT hu) measurableSet_Ioo

theorem redrawEvidence_bias (hT : M.T = 1) :
    M.evidence < ∫ ω, redrawEvidence M ω ∂runLaw M.toSamplerData 0 := by
  obtain ⟨he,hi⟩ := redrawEvidence_excess M hT
  rw [← sub_pos,he]
  have hp (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : 0 < redrawBias (redrawMass M u) :=
    redrawBias_pos (redrawMass_mem M hu)
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => (hp u hu).le) hi).mpr
  refine lt_of_lt_of_le (show 0 < volume (Ioo (0:ℝ) 1) by simp [Real.volume_Ioo]) (measure_mono ?_)
  exact fun u hu => ⟨(hp u hu).ne',hu⟩

end ParticleReview
