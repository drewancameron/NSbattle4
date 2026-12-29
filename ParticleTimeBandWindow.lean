module

public import ParticleBandCutoff

/-! # A relative window for the time approximation

Fix the lower and upper multiples before taking the population limit.
Any strict relative window around the exact fluid rank then contains
the post-replacement maximum with probability tending to one.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- Lower and upper margins can be chosen separately, as required
for the support of the step approximation and the local peak bound. -/
theorem time_band_window {l η : ℝ} (hl : l < 1) (hη : 0 < η) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) ∉
        Ioo (l * r (t n)) ((1 + η) * r (t n))}) atTop (𝓝 0) := by
  obtain ⟨w,_,hw,hrel⟩ := band_slow (band_rank_large M hδ hd hbig ht)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (gaussian_cutoff_band_growing M hδ hd hbig ht hw)
  filter_upwards [hrel.eventually_le_const (lt_min (sub_pos.mpr hl) hη)] with n hn
  have hr : 0 < r (t n) := exp_pos _
  have h := (div_le_iff₀ hr).mp hn
  rw [min_mul_of_nonneg _ _ hr.le,le_min_iff] at h
  refine measureReal_mono ?_
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  refine le_of_not_gt fun hbad => hω ?_
  have hh := abs_lt.mp hbad
  exact ⟨by linarith only [hh.1,h.1],by linarith only [hh.2,h.2]⟩

end ParticleReview.Shrinking
