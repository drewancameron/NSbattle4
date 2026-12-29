module

public import ParticleModerateEndpointPower
public import ParticleModeratePeak

/-! # Endpoint tightness for every shrinking tolerance on the original row

The population exponent is the smaller of one half and 2b/d. The
tolerance-dependent version improves the scale above the population mesh
in dimensions strictly above 4b. All results use the actual uncapped hit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem shrinking_time_endpoint_weighted (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    let p := min (1/2) (peakExponent M)
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      B ≤ (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n) *
        |t n - firstHitTime M (δ n) n ω|} ≤ η :=
  shrinking_time_endpoint_of_bound M (gaussian_small_cut_endpoint M)
    (lt_min (by norm_num) (peakExponent_pos M)) (min_le_left ..) (min_le_right ..) hδ hd ht hη

theorem shrinking_time_endpoint_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      B ≤ (population n)^(min (1/2) (peakExponent M)) *
        |t n - firstHitTime M (δ n) n ω|} ≤ η :=
  shrinking_time_power_tight_of_bound M (gaussian_small_cut_endpoint M) hδ hd ht hη

theorem shrinking_time_endpoint_vanish (hdim : 4 * M.b < (d:ℝ))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ (population n)^(peakExponent M) * |t n - firstHitTime M (δ n) n ω|})
      atTop (𝓝 0) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M < 1/2 := (div_lt_iff₀ hd').mpr (by linarith)
  exact shrinking_time_endpoint_vanish_of_bound M (gaussian_small_cut_endpoint M)
    hp hδ hd ht hbig ε hε

end ParticleReview.Shrinking
