module

public import ParticleLatePeakGeometry

/-! # Oscillation estimate near the peak

Compare the model exponent 2b/d to a candidate likelihood exponent p.
The resulting bound is uniform inside each sufficiently small strict cut.
-/

@[expose] public section
noncomputable section
open Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

theorem peak_oscillation_power {p : ℝ} (hp : p ≤ peakExponent M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ x, M.mass x < A → 1 - c * A^p ≤ M.likelihood x := by
  obtain ⟨_,c,_,hc,h⟩ := peak_deficit_bounds M
  have ht : ∀ᶠ s : ℝ in atTop, ∀ x, M.mass x < r s → 1 - c * (r s)^p ≤ M.likelihood x := by
    filter_upwards [h,eventually_ge_atTop (0 : ℝ)] with s hs hpos
    intro x hx
    apply sub_le_comm.mp
    apply (hs.2 x hx).trans
    rw [r,← Real.exp_mul,neg_mul,mul_comm s p]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hp hpos))) hc.le
  have hl : Tendsto (fun A : ℝ => -Real.log A) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨c,hc,?_⟩
  filter_upwards [hl.eventually ht,self_mem_nhdsWithin] with A hA hpos
  simpa only [r,neg_neg,Real.exp_log (show 0 < A from hpos)] using hA

theorem peak_oscillation_linear (hd : (d : ℝ) ≤ 2 * M.b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ x, M.mass x < A → 1 - c * A ≤ M.likelihood x := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1 ≤ peakExponent M := (one_le_div hd').mpr hd
  simpa only [Real.rpow_one] using peak_oscillation_power M hp

end ParticleReview.Shrinking
