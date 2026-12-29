module

public import ParticleBandBase
public import ParticleOccupancyAnnulus
public import ParticleOccupancyContinue
import ParticleOccupancyWindow

/-! # Historical entrance with a diverging budget above the mesh

At the earlier tolerance 8δ the whole target lies inside half the
limiting rank scale of that stop. The logarithmic budget changes by
a fixed additive constant in log time. Presence at the earlier stop
therefore implies a visit by the original strict hit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {A : ℕ → Set (Point d)}

/-- The target need not lie below the actual maximum at the original
stop. The conclusion concerns visits at some time up to that index. -/
theorem band_large (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2 * r (t n))
    (hlarge : ModeLarge M δ A) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ω ∈ occupancyMissed M (A n) n (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0) := by
  let ρ (n : ℕ) := 8 * δ n
  have hρ (n) : 0 < ρ n := mul_pos (by norm_num) (hδ n)
  have h0 : Tendsto ρ atTop (𝓝 0) := by simpa using hd.const_mul 8
  have hle (n) : δ n ≤ ρ n := le_mul_of_one_le_left (hδ n).le (by norm_num)
  have hh : Tendsto (fun n => population n * ρ n) atTop atTop :=
    tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (hle n)
      (by unfold population; positivity)) hbig
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hb : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < M.evidence / 2 * ρ n := by
    filter_upwards [hs,(band_rank_ratio M hδ hd ht).eventually_le_const
      (show M.evidence < 2 * M.evidence by linarith only [hz])] with n hm hr y hy
    apply (hm y hy).trans_le
    unfold ρ
    linarith only [(div_le_iff₀ (hδ n)).mp hr]
  have hg : ModeLarge M ρ A := by
    apply tendsto_atTop_mono' _ _ (hlarge.atTop_div_const two_pos)
    filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop (2 * log 8)] with n hn
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    unfold ρ
    rw [mul_comm (8:ℝ),← div_div,log_div (one_div_pos.mpr (hδ n)).ne' (by norm_num)]
    linarith only [hn]
  have h := (gaussian_mode_iff M hA hρ h0 hh (half_lt_self hz) hb).mpr hg
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono fun ω hw => hw _ (stopIndex_antitone M n ω (hδ n) (hle n))) h

end ParticleReview.Shrinking
