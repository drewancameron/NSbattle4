module

public import ParticleOccupancyScale
public import ParticleOccupancyCuts

/-! # Geometric survival on the occupancy scale

A pure analysis limit for the finer law below the population mesh.  With
`L_N → ∞`, a per-event miss factor `1 - c / L_N` iterated over
`⌊L_N u⌋ - j_N` events tends to `exp (-(c u))` whenever `j_N / L_N → 0`.

For `L_N = N R_N`, with `N = population n` and `R_N = occupancyScale n (δ n)`,
the fixed prefix `j_N = completed n J = ⌊N J⌋` is negligible when
`N δ_N → 0`, and it is eventually at most `⌊L_N u⌋` for every fixed `u > 0`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

/-- Iterating the factor `1 - c / L_N` over `⌊L_N u⌋ - j_N` steps, with truncated
subtraction and `j_N = o(L_N)`, gives `exp (-(c u))`. -/
theorem fine_geometric {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) {u c : ℝ} (hu : 0 < u)
    (hc : 0 < c) {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ) / L n) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - c / L n) ^ (⌊L n * u⌋₊ - j n)) atTop
      (𝓝 (Real.exp (-(c * u)))) := by
  have hfloor : Tendsto (fun n => (⌊L n * u⌋₊ : ℝ) / L n) atTop (𝓝 u) := by
    have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hu.le).comp hl
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, mul_comm]
  have hlow : Tendsto (fun n => ((⌊L n * u⌋₊ : ℝ) - j n) / L n) atTop (𝓝 u) := by
    have h := hfloor.sub hj
    rw [sub_zero] at h
    exact h.congr fun n => (sub_div _ _ _).symm
  have hratio : Tendsto (fun n => ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) / L n) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hfloor ?_ ?_
    · filter_upwards [hl.eventually_gt_atTop 0] with n hn
      refine div_le_div_of_nonneg_right ?_ hn.le
      have h : ⌊L n * u⌋₊ ≤ ⌊L n * u⌋₊ - j n + j n := le_tsub_add
      have h' : (⌊L n * u⌋₊ : ℝ) ≤ ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) + j n := by
        exact_mod_cast h
      linarith only [h']
    · filter_upwards [hl.eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn.le
  have hlog : Tendsto (fun n => L n * log (1 + -c / L n)) atTop (𝓝 (-c)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-c)).comp hl
  have hexp := (Real.continuous_exp.tendsto _).comp (hratio.mul hlog)
  rw [show u * -c = -(c * u) by ring] at hexp
  refine hexp.congr' ?_
  filter_upwards [hl.eventually_gt_atTop c] with n hn
  have hL : 0 < L n := hc.trans hn
  have hpos : 0 < 1 - c / L n := sub_pos.mpr ((div_lt_one hL).mpr hn)
  simp only [Function.comp_apply]
  rw [show 1 + -c / L n = 1 - c / L n by ring,
    show ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) / L n * (L n * log (1 - c / L n)) =
      ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) * log (1 - c / L n) by field_simp,
    Real.exp_nat_mul, Real.exp_log hpos]

/-- Below the population mesh the normalisation `N R_N` diverges. -/
theorem fine_geometric_scale {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    Tendsto (fun n => population n * occupancyScale n (δ n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (occupancyScale_tendsto hδ hr)
  have hN : (1:ℝ) ≤ population n := by
    unfold population
    linarith only [n.cast_nonneg (α := ℝ)]
  exact le_mul_of_one_le_left (occupancyScale_pos n (δ n)).le hN

/-- A fixed prefix of `⌊N J⌋` events is negligible on the scale `N R_N`. -/
theorem fine_completed_ratio {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) {J : ℝ} (hJ : 0 ≤ J) :
    Tendsto (fun n => (completed n J : ℝ) / (population n * occupancyScale n (δ n)))
      atTop (𝓝 0) := by
  have hup : Tendsto (fun n => J / occupancyScale n (δ n)) atTop (𝓝 0) :=
    (occupancyScale_tendsto hδ hr).const_div_atTop J
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => ?_) (fun n => ?_)
  · exact div_nonneg (Nat.cast_nonneg _) (occupancyNorm_pos n (δ n)).le
  · have hN : 0 < population n := by unfold population; positivity
    have hs := occupancyScale_pos n (δ n)
    have hfl : (completed n J : ℝ) ≤ population n * J := by
      unfold completed
      exact Nat.floor_le (mul_nonneg hN.le hJ)
    change (completed n J : ℝ) / (population n * occupancyScale n (δ n)) ≤
      J / occupancyScale n (δ n)
    rw [div_le_div_iff₀ (mul_pos hN hs) hs]
    nlinarith only [mul_le_mul_of_nonneg_right hfl hs.le]

/-- A fixed prefix of `⌊N J⌋` events eventually ends by `⌊N R_N u⌋`. -/
theorem fine_completed_le {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (J : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, completed n J ≤ ⌊population n * occupancyScale n (δ n) * u⌋₊ := by
  filter_upwards [(occupancyScale_tendsto hδ hr).eventually_ge_atTop (J / u)] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hle : J ≤ occupancyScale n (δ n) * u := (div_le_iff₀ hu).mp hn
  unfold completed
  refine Nat.floor_le_floor ?_
  calc population n * J ≤ population n * (occupancyScale n (δ n) * u) :=
        mul_le_mul_of_nonneg_left hle hN.le
    _ = population n * occupancyScale n (δ n) * u := by ring

/-- The geometric limit on the occupancy scale after a fixed prefix of `⌊N J⌋` events. -/
theorem fine_geometric_completed {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) {u c : ℝ} (hu : 0 < u)
    (hc : 0 < c) {J : ℝ} (hJ : 0 ≤ J) :
    Tendsto (fun n => (1 - c / (population n * occupancyScale n (δ n))) ^
      (⌊population n * occupancyScale n (δ n) * u⌋₊ - completed n J)) atTop
      (𝓝 (Real.exp (-(c * u)))) :=
  fine_geometric (fine_geometric_scale hδ hr) hu hc (fine_completed_ratio hδ hr hJ)

end ParticleReview.Shrinking
