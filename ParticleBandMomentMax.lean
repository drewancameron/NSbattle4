module

public import ParticleBandShared
public import ParticleBandMomentWeight

/-! # A cubic tail for the stopped maximum

For a deviation of y band widths, test the two levels half that far
from the crossing. Tests outside [0,1] cannot witness the corresponding
deviation. Both active tests are supported in a cut of mass at most y r.
Consequently a sixth-power bound for totals at their own square-root
mass scale gives a cubic bound in the original band units. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

private def bandCutError (n : ℕ) (s y a : ℝ) : Set (Noise M.toSamplerData n) :=
  {ω | a ∈ Icc (0:ℝ) 1 ∧ ∃ k : ℕ, y/4 * bandWidth n s ≤
    |gridTotal (.gaussian M) (rankMark M a) n ω k - a|}

private theorem bandCutError_bound {n : ℕ} {s y a C : ℝ} (hC : 0 < C)
    (hcut : ∀ A z : ℝ, 1 / population n ≤ A → A ≤ 1 → 0 < z →
      SmallCutBound M n A (z * sqrt A) (C / z ^ 6))
    (hmesh : 1 / population n ≤ r s) (hr : r s ≤ 1) (hy : 1 ≤ y) (ha : a ≤ y * r s) :
    (runLaw M.toSamplerData n).real (bandCutError M n s y a) ≤ 4^6 * C / y^3 := by
  have hy' := zero_lt_one.trans_le hy
  by_cases hu : a ∈ Icc (0:ℝ) 1
  · let A := min 1 (y * r s)
    have hp : 0 < population n := by unfold population; positivity
    have hr' : 0 < r s := exp_pos _
    have hA : 1 / population n ≤ A :=
      hmesh.trans (le_min hr (le_mul_of_one_le_left hr'.le hy))
    have h := hcut A (sqrt y / 4) hA (min_le_left ..) (by positivity)
      (rankMark_measurable M a) (rankMark_bound M a)
      (fun x hx => ite_eq_right ((le_min hu.2 ha).trans hx).not_gt)
    rw [integral_rankMark M hu,div_pow,div_div_eq_mul_div,
      show sqrt y ^ 6 = y^3 by rw [show 6 = 2*3 by decide,pow_mul,sq_sqrt hy'.le],
      mul_comm C] at h
    refine (measureReal_mono ?_).trans h
    rintro ω ⟨_,k,hk⟩
    refine ⟨k,le_trans ?_ (mul_le_mul_of_nonneg_left hk (sqrt_nonneg _))⟩
    have hw : sqrt (population n) * bandWidth n s = sqrt (r s) := by
      rw [bandWidth,← sqrt_mul hp.le,mul_div_cancel₀ _ hp.ne']
    rw [mul_left_comm (sqrt (population n)),hw]
    refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (show A ≤ y*r s from min_le_right ..))
      (by positivity : 0 ≤ sqrt y / 4)).trans_eq ?_
    rw [sqrt_mul hy'.le,← mul_assoc,div_mul_eq_mul_div,mul_self_sqrt hy'.le]
  · have he : bandCutError M n s y a = ∅ := eq_empty_of_forall_notMem fun _ h => hu h.1
    rw [he,measureReal_empty]
    positivity

private theorem bandCutError_witness (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {s y : ℝ} (hr1 : r s ≤ 1) (hy : 0 < y)
    (hv : |remainingWeight n k - r s| < y/4 * bandWidth n s)
    (hq : y ≤ |(currentMass M n ω k - r s) / bandWidth n s|) :
    ω ∈ bandCutError M n s y (r s - y/2 * bandWidth n s) ∪
      bandCutError M n s y (r s + y/2 * bandWidth n s) := by
  have hw := bandWidth_pos n s
  have hpos := mul_pos hy hw
  let S := RefreshSchedule.gaussian M
  have hm : S.currentMass n ω k ∈ Icc (0:ℝ) 1 := by
    rw [← S.mass_deleted_succ]
    exact ⟨ENNReal.toReal_nonneg,(M.mass_lt_one _).le⟩
  rw [← RefreshSchedule.gaussian_currentMass,abs_div,abs_of_pos hw,le_div_iff₀ hw,le_abs] at hq
  rw [abs_lt] at hv
  have hr : 0 < r s := exp_pos _
  change y * bandWidth n s ≤ S.currentMass n ω k - r s ∨
    y * bandWidth n s ≤ -(S.currentMass n ω k - r s) at hq
  rcases hq with hu | hl
  · right
    have hu' : r s + y/2 * bandWidth n s ≤ S.currentMass n ω k := by
      linarith only [hu,hpos]
    refine ⟨⟨by positivity,hu'.trans hm.2⟩,k,?_⟩
    have he := lt_of_not_ge (mt (rankTotal_bridge S _ n ω k).1.mpr hu'.not_gt)
    exact le_abs.mpr (.inr (by linarith only [he,hv.2]))
  · left
    have hl' : S.currentMass n ω k < r s - y/2 * bandWidth n s := by
      linarith only [hl,hpos]
    refine ⟨⟨hm.1.trans hl'.le,by linarith only [hr1,hpos]⟩,k,?_⟩
    have he := (rankTotal_bridge S _ n ω k).1.mp hl'
    exact le_abs.mpr (.inl (by linarith only [he,hv.1]))

/-- Cubic tails for the uncapped post-replacement maximum on the original Gaussian row. -/
theorem band_max_tail (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ |bandMax M δ t n ω|} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,hcut⟩ := gaussian_band_mark_tail M
  obtain ⟨D,hD,hweight⟩ := band_weight_tail M hδ hd hbig ht
  refine ⟨max (4^3) (4^3 * D + 2 * (4^6 * C)),by positivity,?_⟩
  have hl := band_rank_large M hδ hd hbig ht
  filter_upwards [hweight,hl.eventually_ge_atTop 1,(band_relative hl).eventually_le_const one_pos]
    with n hn hlarge hrel
  have hp : 0 < population n := by unfold population; positivity
  have hr : 0 < r (t n) := exp_pos _
  have hr' : r (t n) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (ht n).1.le)
  have hw : bandWidth n (t n) ≤ r (t n) := (div_le_one hr).mp hrel
  have hmesh : 1 / population n ≤ r (t n) := (div_le_iff₀' hp).mpr hlarge
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  by_cases hu : 4 ≤ y
  · have h₁ := bandCutError_bound M hC (hcut n) hmesh hr' hy (a := r (t n) - y/2 * bandWidth n (t n))
      ((sub_le_self _ (mul_nonneg (by positivity) (bandWidth_pos _ _).le)).trans
        (le_mul_of_one_le_left hr.le hy))
    have h₂ := bandCutError_bound M hC (hcut n) hmesh hr' hy (a := r (t n) + y/2 * bandWidth n (t n))
      (by linarith only [mul_le_mul_of_nonneg_left hw hy'.le,
        mul_le_mul_of_nonneg_right hu hr.le,hr])
    have hv := hn (y/4) (by linarith)
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
      ((add_le_add hv ((measureReal_union_le ..).trans (add_le_add h₁ h₂))).trans ?_))
    · intro ω hω
      exact or_iff_not_imp_left.mpr fun h =>
        bandCutError_witness M n ω _ hr' hy' (lt_of_not_ge h) hω
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
      rw [div_pow,div_div_eq_mul_div]
      exact le_of_eq (by ring)
  · refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr
      ((pow_le_pow_left₀ hy'.le (lt_of_not_ge hu).le 3).trans (le_max_left ..)))

end ParticleReview.Shrinking
