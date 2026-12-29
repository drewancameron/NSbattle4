module

public import ParticleBandHighTail
public import ParticleBandShared
public import ParticleLateStopControl

/-! # Strict deficits at the actual hit

The tail constant is uniform over deterministic levels between zero
and twice the crossing rank. The supremum over completed indices in
the small-cut estimate includes the strict hit on every stream.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t a : ℕ → ℝ}
variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
  (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1))

include hδ hd hbig ht

/-- A single constant works for each deterministic level, even below the mesh. -/
theorem band_deficit_six_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a ∈ Icc (0:ℝ) (2 * r (t n)), ∀ y : ℝ, 0 < y →
      (runLaw M.toSamplerData n).real {ω | y ≤ |bandDeficit M δ t n ω a|} ≤ C / y ^ 6 := by
  obtain ⟨K,hK,hk⟩ := gaussian_band_mark_tail M
  refine ⟨K * (sqrt 2)^6,by positivity,?_⟩
  filter_upwards [(band_rank_zero M hδ hd ht).eventually_le_const (half_pos one_pos),
    (band_rank_large M hδ hd hbig ht).eventually_ge_atTop 1] with n hn hlarge
  intro a hlevel y hy
  have hp : 0 < population n := by unfold population; positivity
  have hr : 0 < r (t n) := exp_pos _
  have hm : 1 / population n ≤ 2 * r (t n) :=
    ((div_le_iff₀' hp).mpr hlarge).trans (by linarith only [hr])
  have hb : 2 * r (t n) ≤ 1 := by linarith only [hn]
  have hs := hk n (2 * r (t n)) (y / sqrt 2) hm hb (by positivity)
    (rankMark_measurable M a) (rankMark_bound M a)
    (fun x hx => ite_eq_right (hlevel.2.trans hx).not_gt)
  rw [integral_rankMark M ⟨hlevel.1,hlevel.2.trans hb⟩,div_pow,div_div_eq_mul_div,
    sqrt_mul two_pos.le,← mul_assoc,div_mul_cancel₀ _ (by positivity : sqrt 2 ≠ 0)] at hs
  refine (measureReal_mono ?_).trans hs
  intro ω hω
  refine ⟨stopIndex M.toSamplerData n ω (δ n),?_⟩
  change y ≤ |bandDeficit M δ t n ω a| at hω
  rw [bandDeficit,abs_div,abs_of_pos (bandWidth_pos ..),le_div_iff₀ (bandWidth_pos ..),
    abs_sub_comm a,bandWidth,sqrt_div hr.le,← mul_div_assoc,
    div_le_iff₀' (sqrt_pos.mpr hp)] at hω
  exact hω

include ha in
theorem band_deficit_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | y ≤ |bandDeficit M δ t n ω (a n)|} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,h⟩ := band_deficit_six_tail M hδ hd hbig ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h,band_relative_level ha] with n hn han
  intro y hy
  have hy' := zero_lt_one.trans_le hy
  exact (hn _ ⟨han.1.le,han.2⟩ y hy').trans (div_le_div_of_nonneg_left hC.le
    (pow_pos hy' _) (pow_le_pow_right₀ hy (by decide)))

end ParticleReview.Shrinking
