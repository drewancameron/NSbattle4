module

public import ParticleBandWeight
public import ParticleBandBridge

/-! # Live fraction outside a strict cut on the width of the crossing band

At the first strict hit the root-count scaled fraction of live labels at
rank at least `a` is compared with the positive part of the assigned mass
minus the completed strict rank total, in units of the band width.
The comparison is deterministic given the weight error and is therefore
simultaneous over all strict levels, including levels chosen from the run. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- On every stream, at every completed event and every strict level, the
scaled live fraction outside the cut differs from the scaled positive part
by at most twice the weight error divided by the band width. -/
theorem band_fraction_error (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (s : ℝ) :
    |Real.sqrt (population n * r s) * (1 - liveMean M.toSamplerData n ω k (rankMark M a)) -
        max 0 ((r s - gridTotal (.gaussian M) (rankMark M a) n ω k) / bandWidth n s)| ≤
      2 * |remainingWeight n k - r s| / bandWidth n s := by
  have hw := bandWidth_pos n s
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r s := exp_pos _
  have hv : 0 < remainingWeight n k := exp_pos _
  have hs : Real.sqrt (population n * r s) * bandWidth n s = r s := by
    rw [bandWidth, ← Real.sqrt_mul (mul_pos hN hr).le,
      show population n * r s * (r s / population n) = r s * r s by field_simp,
      Real.sqrt_mul_self hr.le]
  have hid := band_fraction_identity M a n ω k
  have hm (x : Point d) : 0 ≤ rankMark M a x := by
    unfold rankMark cutTest
    split <;> simp
  have hG : 0 ≤ gridTotal (.gaussian M) (rankMark M a) n ω k := by
    by_contra hneg
    have hlt := lt_of_not_ge hneg
    have hlive := (rankTotal_bridge (RefreshSchedule.gaussian M) a n ω k).2
    rw [RefreshSchedule.gaussian_liveMean,
      min_eq_right ((div_neg_of_neg_of_pos hlt hv).le.trans zero_le_one)] at hlive
    have h0 : 0 ≤ liveMean M.toSamplerData n ω k (rankMark M a) :=
      div_nonneg (Finset.sum_nonneg fun i _ => hm _) (by positivity)
    rw [hlive] at h0
    exact (div_neg_of_neg_of_pos hlt hv).not_ge h0
  set X := 1 - liveMean M.toSamplerData n ω k (rankMark M a) with hX
  set G := gridTotal (.gaussian M) (rankMark M a) n ω k with hGdef
  set v := remainingWeight n k with hvdef
  have hX0 : 0 ≤ X := by
    have h : 0 ≤ X * v := hid ▸ le_max_left _ _
    exact nonneg_of_mul_nonneg_left h hv
  have hX1 : X ≤ 1 := by
    have h : X * v ≤ 1 * v := by
      rw [hid, one_mul]
      exact max_le hv.le (sub_le_self _ hG)
    exact le_of_mul_le_mul_right h hv
  have h1 : |max 0 (v - G) - max 0 (r s - G)| ≤ |v - r s| := by
    have h := abs_max_sub_max_le_abs (v - G) (r s - G) 0
    rwa [max_comm, max_comm (r s - G), sub_sub_sub_cancel_right] at h
  have hmax : max 0 ((r s - G) / bandWidth n s) = max 0 (r s - G) / bandWidth n s := by
    rw [← max_div_div_right hw.le, zero_div]
  rw [le_div_iff₀ hw, ← abs_of_pos hw, ← abs_mul, abs_of_pos hw, sub_mul,
    mul_right_comm, hs, hmax, div_mul_cancel₀ _ hw.ne']
  calc
    |r s * X - max 0 (r s - G)| =
        |(r s - v) * X + (max 0 (v - G) - max 0 (r s - G))| := by
      rw [← hid]
      ring_nf
    _ ≤ |(r s - v) * X| + |max 0 (v - G) - max 0 (r s - G)| := abs_add_le _ _
    _ ≤ |v - r s| + |v - r s| := by
      refine add_le_add ?_ h1
      rw [abs_mul, abs_of_nonneg hX0, abs_sub_comm]
      exact mul_le_of_le_one_right (abs_nonneg _) hX1
    _ = 2 * |v - r s| := by ring

/-- At the exact fluid crossing and the first strict hit, the scaled live
fraction outside a strict cut agrees with the scaled positive part of the
assigned mass minus the completed rank total, simultaneously over all levels.
Every positive shrinking tolerance is allowed. -/
theorem band_fraction (M : Model d) {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ a : ℝ,
      let k := stopIndex M.toSamplerData n ω (δ n)
      ε ≤ |Real.sqrt (population n * r (t n)) *
          (1 - liveMean M.toSamplerData n ω k (rankMark M a)) -
        max 0 ((r (t n) - gridTotal (.gaussian M) (rankMark M a) n ω k) /
          bandWidth n (t n))|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (band_weight_all M hδ hd ht (half_pos he))
  rintro ω ⟨a, ha⟩
  have hw := bandWidth_pos n (t n)
  have h := (le_div_iff₀ hw).mp ((show ε ≤ _ from ha).trans
    (band_fraction_error M a n ω (stopIndex M.toSamplerData n ω (δ n)) (t n)))
  show ε / 2 * bandWidth n (t n) ≤
    |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)|
  linarith

end ParticleReview.Shrinking
