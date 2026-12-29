module

public import ParticleModerateHitTransfer
public import ParticleModerateDriftCoarse
import ParticlePlateauPositive
import RefreshBackwardGaussian

/-! # Moderate deviations for the capped strict clearance time

The event that the search reaches the last grid point is negligible at every
moderate speed. This includes successful first clearance at the cap. The
time fluctuation agrees exponentially with the negative unit-cut record on
the original Gaussian row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {b H : ℝ} {h : ℕ → ℝ}

theorem hit_cap_negligible (hh : Scale h) (hb : 0 ≤ b) (hH : b < H) :
    Negligible (runLaw M.toSamplerData) h
      (fun n => {ω | hit (.gaussian M) H b n ω = completed n H}) := by
  obtain ⟨hg,bg⟩ := hit_mark M b
  exact (hit_transfer M hh hb hH (tight_record M hh hb hg bg)
    (coarse_drift M hh (hb.trans hH.le) hg bg)).1

theorem hit_equivalent (hh : Scale h) (hb : 0 ≤ b) (hH : b < H) :
    Equivalent (runLaw M.toSamplerData) h
      (fun n ω => sqrt (population n) * (hitTime (.gaussian M) H b n ω - b))
      (fun n ω => -centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))) := by
  obtain ⟨hg,bg⟩ := hit_mark M b
  exact (hit_transfer M hh hb hH (tight_record M hh hb hg bg)
    (coarse_drift M hh (hb.trans hH.le) hg bg)).2

theorem hit_variance_pos (hb : 0 < b) :
    0 < xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1)) := by
  obtain ⟨hg,bg⟩ := hit_mark M b
  have hv := clock_variance_pos (.gaussian M) (RefreshSchedule.gaussian_reversible M) hb
  rw [RefreshSchedule.gaussian_moves,
    refreshXiCov_gaussian_eq_xiCov M _ _ _ _ hg hg bg bg] at hv
  exact hv

end ParticleReview.Moderate
