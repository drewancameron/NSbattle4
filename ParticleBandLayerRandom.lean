module

public import ParticleBandLayerTail

/-! # Scaled layers at random offsets

For a large layer at offset R, either R is far to the left or the
deterministic test at offset −y/2 witnesses a large layer too. The mark
in the latter test depends only on the row and threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem bandLayer_range (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (D : ℝ) :
    bandLayer M δ t n ω D ∈ Icc 0 (sqrt (population n * r (t n))) := by
  let k := stopIndex M.toSamplerData n ω (δ n)
  let a := r (t n) + D * bandWidth n (t n)
  have hu := abs_liveMean (.gaussian M) (rankMark_bound M a) n ω k
  rw [RefreshSchedule.gaussian_liveMean] at hu
  have hl : 0 ≤ liveMean M.toSamplerData n ω k (rankMark M a) := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    unfold rankMark cutTest
    split <;> simp
  exact ⟨mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr ((le_abs_self _).trans hu)),
    mul_le_of_le_one_right (sqrt_nonneg _) (sub_le_self _ hl)⟩

theorem bandLayer_antitone (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (bandLayer M δ t n ω) := by
  intro A B h
  have hab := add_le_add_right (mul_le_mul_of_nonneg_right h (bandWidth_pos n (t n)).le)
    (r (t n))
  unfold bandLayer liveMean
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)) _)
    (sqrt_nonneg _)
  unfold rankMark cutTest
  split_ifs with ha hb hb
  · exact le_rfl
  · exact (hb (ha.trans_le hab)).elim
  · exact zero_le_one
  · exact le_rfl

private theorem band_layer_witness (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    {R y : ℝ} (hy : 0 < y) (h : y ≤ |bandLayer M δ t n ω R|)
    (he : 2 * |R| + 8 * bandWeightError M δ t n ω < y) :
    y / 4 ≤ |bandAt M δ t n ω (-(y / 2))| := by
  have hw : 0 ≤ bandWeightError M δ t n ω :=
    div_nonneg (abs_nonneg _) (bandWidth_pos ..).le
  have hr : -(y / 2) ≤ R := by linarith only [he,hw,neg_abs_le R]
  rw [abs_of_nonneg (bandLayer_range M δ t n ω R).1] at h
  have hlarge := ((h.trans (bandLayer_antitone M δ t n ω hr)).trans
    (le_abs_self _)).trans (bandLayer_abs_le M δ t n ω (-(y / 2)))
  rw [abs_neg,abs_of_pos (half_pos hy)] at hlarge
  linarith only [he,hlarge,abs_nonneg R]

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- Any offset on the same stream with a cubic absolute tail has a
scaled layer with a cubic tail. No independence is required. -/
theorem band_layer_random_tail {R : ∀ n, Noise M.toSamplerData n → ℝ}
    (hR : CubicTail (runLaw M.toSamplerData) (fun n ω => |R n ω|)) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => |bandLayer M δ t n ω (R n ω)|) := by
  obtain ⟨C,hC,hc⟩ := (hR.const_mul two_pos).add
    ((band_weight_cubic M hδ hd hbig ht).const_mul (by norm_num : (0:ℝ) < 8))
  obtain ⟨B,hB,hb⟩ := band_deficit_six_tail M hδ hd hbig ht
  refine ⟨C + B * 4^6,by positivity,?_⟩
  filter_upwards [hc,hb] with n hn hd
  intro y hy
  have hp := zero_lt_one.trans_le hy
  by_cases hsmall : y ≤ sqrt (population n * r (t n))
  · have hw := bandWidth_pos n (t n)
    have hr : 0 < r (t n) := exp_pos _
    have hyw : y * bandWidth n (t n) ≤ r (t n) := by
      rwa [← le_div_iff₀ hw,← inv_div,band_relative_eq,inv_inv]
    have ha : r (t n) + -(y / 2) * bandWidth n (t n) ∈ Icc (0:ℝ) (2 * r (t n)) :=
      ⟨by linarith only [hyw,hr],by linarith only [mul_pos hp hw,hr]⟩
    have htest := hd _ ha (y / 4) (by positivity)
    rw [div_pow,div_div_eq_mul_div] at htest
    rw [add_div]
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      (add_le_add (hn y hy) (htest.trans (div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_right₀ hy (by decide))))))
    intro ω hω
    exact or_iff_not_imp_left.mpr fun he =>
      band_layer_witness M δ t n ω (R := R n ω) hp hω (lt_of_not_ge he)
  · refine (measureReal_mono (s₂ := ∅) ?_).trans (by rw [measureReal_empty]; positivity)
    intro ω hω
    have hr := bandLayer_range M δ t n ω (R n ω)
    exact (hsmall (le_trans hω ((abs_of_nonneg hr.1).le.trans hr.2))).elim

end ParticleReview.Shrinking
