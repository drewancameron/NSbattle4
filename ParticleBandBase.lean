module

public import ParticleShrinkingGaussian
public import ParticleShrinkingCentre
public import ParticleMeshRank

/-! # Scale of the cutoff band at the exact fluid crossing -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- Square-root scale for prior rank at deterministic time t. -/
def bandWidth (n : ℕ) (t : ℝ) : ℝ := sqrt (r t / population n)

theorem bandWidth_pos (n : ℕ) (t : ℝ) : 0 < bandWidth n t :=
  sqrt_pos.mpr (div_pos (exp_pos _) (by unfold population; positivity))

theorem band_rank_ratio (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => r (t n) / δ n) atTop (𝓝 M.evidence) :=
  centre_ratio M hδ hd (fun n => (ht n).1)
    (fun n => (likelihood_gap_eq M _ _).mpr (ht n).2)

theorem band_rank_zero (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => r (t n)) atTop (𝓝 0) := by
  have h := (band_rank_ratio M hδ hd ht).mul hd
  rw [mul_zero] at h
  exact h.congr fun n => div_mul_cancel₀ _ (hδ n).ne'

theorem band_rank_large (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => population n * r (t n)) atTop atTop := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  apply tendsto_atTop_mono' _ _ (hbig.atTop_mul_const (half_pos hz))
  filter_upwards [(band_rank_ratio M hδ hd ht).eventually_const_le (half_lt_self hz)] with n hn
  rw [mul_assoc,mul_comm (δ n)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hδ n)).mp hn)
    (by unfold population; positivity)

end ParticleReview.Shrinking
