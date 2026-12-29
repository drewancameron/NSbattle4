module

public import ParticleTimeMomentBound
public import ParticleTimeMomentProjection

/-! # Moments of the actual physical time at the population mesh

The exact late-tail criterion applies under the smooth model alone.
A cubic tail on the normalized log remainder implies it. The positive
part of the advance needs no prior log tail assumption. The same holds
for the rank average and limiting moments in `ParticleTimeMomentRank`
and `ParticleTimeMomentProjection`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ} {ρ : ℝ}

private theorem time_exponent_le (hdim : 4*M.b ≤ (d:ℝ)) : peakExponent M ≤ 1/2 := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  exact (div_le_iff₀ hd).mpr (by linarith only [hdim])

variable (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (hdim : 4*M.b ≤ (d:ℝ))
include hx hδ hr hρ ht hdim

/-- The only possible obstruction to moment convergence is the upper
tail of the physical time, beyond the crossing plus two. -/
theorem mesh_time_moments_iff :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id ↔
        NegligibleDelay M δ t (fun n => (population n)^peakExponent M) :=
  shrinking_time_moments_iff M hδ (mesh_tolerance_zero hρ) ht (peakExponent_pos M)
    (time_exponent_le M hdim) le_rfl (mesh_time_law M hx hδ hr hρ ht hdim)

/-- The actual positive part, including a zero contribution on late runs. -/
theorem mesh_time_advance_moments :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => max 0 ((population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω)))
      (meshEndpointLaw M x hr : Measure ℝ) (fun z => max 0 z) :=
  shrinking_time_advance_moments M hδ (mesh_tolerance_zero hρ) ht (peakExponent_pos M)
    (time_exponent_le M hdim) le_rfl (mesh_time_law M hx hδ hr hρ ht hdim)

/-- A sufficient probability bound on the same row. -/
theorem mesh_time_moments_of_log (hl : CubicTail (runLaw M.toSamplerData) (fun n ω =>
    sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|)) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => (population n)^peakExponent M * (t n - firstHitTime M (δ n) n ω))
      (meshEndpointLaw M x hr : Measure ℝ) id := by
  have hp := time_exponent_le M hdim
  have hd := mesh_tolerance_zero hρ
  obtain ⟨_,_,hb⟩ := time_tail_of_log M hδ hd ht (time_scale_le hp)
    (time_fluidGap_tail M hδ hd ht (peakExponent_pos M) hp le_rfl) hl
  exact time_moments_of_tail (mesh_time_law M hx hδ hr hρ ht hdim) hb

/-- Actual scaled bias and variance with the two independent sources
written separately. The deterministic fluid subtraction affects only the bias. -/
theorem mesh_time_scale_of_delay
    (h : NegligibleDelay M δ t (fun n => (population n)^peakExponent M)) :
    let A := (meshRankLaw M (meshMass_pos M hr) (peakExponent_pos M) : Measure ℝ)
    let K := fun n => firstHitTime M (δ n) n
    (∀ᶠ n in atTop, MemLp (K n) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => (population n)^peakExponent M *
      (t n - ∫ ω, K n ω ∂runLaw M.toSamplerData n)) atTop
        (𝓝 (meshPeakCoefficient M x *
          ((∫ a, a ∂A) - (ρ*M.evidence)^(peakExponent M) / (peakExponent M + 1)))) ∧
    Tendsto (fun n => ((population n)^peakExponent M)^2 *
      variance (K n) (runLaw M.toSamplerData n)) atTop
        (𝓝 ((meshPeakCoefficient M x)^2 * variance id A +
          if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0)) := by
  have h₁ := (mesh_time_moments_iff M hx hδ hr hρ ht hdim).mpr h
  obtain ⟨hi,_,hm,_,hv⟩ := TimeMoments.scale (X := fun n => firstHitTime M (δ n) n) h₁
    (fun n => rpow_pos_of_pos (by unfold population; positivity) _)
  obtain ⟨_,he,he'⟩ := meshEndpointLaw_moments M x hr hdim
  simp only [id_eq] at hm
  rw [he] at hm
  rw [he'] at hv
  exact ⟨hi,hm,hv⟩

end ParticleReview.Shrinking
