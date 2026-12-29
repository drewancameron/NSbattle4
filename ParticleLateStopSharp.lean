module

public import ParticleLateStopTime
public import ParticleLateStopRate
public import ParticleLateCriticalRate

/-! # Raw stopping-time fluctuations for every d < 4b

The model exponent 2b/d is above one half. Choose a small-cut rate
below one half whose sum with the model exponent reaches one. This
covers every positive deterministic tolerance sequence tending to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem gaussian_small_cut_rate {γ : ℝ} (hg : 0 ≤ γ) (hγ : γ < 1/2) :
    SmallCutRate M γ :=
  smallCutRate_of_bound M hg hγ (gaussian_small_cut_bound M)

private theorem subcritical_rate (hdim : (d : ℝ) < 4 * M.b) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ SmallCutRate M γ ∧ 1 - γ ≤ peakExponent M := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1/2 < peakExponent M := (lt_div_iff₀ hd').mpr (by linarith)
  let γ := max 0 (1 - peakExponent M)
  have hg : 0 ≤ γ := le_max_left ..
  have hγ : γ < 1/2 := max_lt (by norm_num) (by linarith)
  exact ⟨γ,hg,hγ.trans (by norm_num),gaussian_small_cut_rate M hg hγ,
    sub_le_comm.mp (show 1 - peakExponent M ≤ γ from le_max_right ..)⟩

/-- Replacing the physical by the deterministic multiplier has negligible
root-population error on the original row. -/
theorem shrinking_fluid_gap_subcritical (hdim : (d : ℝ) < 4 * M.b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ Real.sqrt (population n) *
      |normalizedRemainder M δ n ω - fluidRemainder M δ t n ω|}) atTop (𝓝 0) := by
  obtain ⟨_,hg,hγ,hs,hp⟩ := subcritical_rate M hdim
  exact shrinking_fluid_gap_of_rate M hg hγ hs hp hδ hd ht ε hε

/-- Use the exact deterministic crossing and the first strict physical hit.
The observed multiplier and standard error use this very same prefix. -/
theorem shrinking_time_subcritical (hdim : (d : ℝ) < 4 * M.b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * M.evidence * D n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨_,hg,hγ,hs,hp⟩ := subcritical_rate M hdim
  exact shrinking_time_of_rate M hg hγ hs hp hδ hd ht

end ParticleReview.Shrinking
