module

public import ParticleFineGeometric

/-! # Geometric survival in the boundary band above the mesh

A pure analysis limit for the boundary band above the population mesh.  With
`L_N → ∞`, a per-event miss factor `1 - c p_N` with `p_N ≥ 0` and
`L_N p_N → τ`, iterated over `⌊L_N u⌋ - j_N` events, tends to
`exp (-(c τ u))` whenever `j_N / L_N → 0`.

The limit `τ = 0` is included, and `p_N` may vanish at any index: the logarithm
of the factor is written as `-(c p_N)` times the difference quotient
`dslope log 1 (1 - c p_N)`, which tends to `deriv log 1 = 1`, so no division by
`p_N` occurs.  The choice `p_N = 1 / L_N`, `τ = 1` recovers `fine_geometric`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

/-- A sequence `p_N` with `L_N p_N` convergent and `L_N → ∞` tends to zero. -/
theorem band_geometric_rate {L p : ℕ → ℝ} {τ : ℝ} (hl : Tendsto L atTop atTop)
    (hτ : Tendsto (fun n => L n * p n) atTop (𝓝 τ)) : Tendsto p atTop (𝓝 0) := by
  refine (hτ.div_atTop hl).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  field_simp

/-- The limit of `L_N p_N` for nonnegative `p_N` is nonnegative. -/
theorem band_geometric_nonneg {L p : ℕ → ℝ} {τ : ℝ} (hl : Tendsto L atTop atTop)
    (hp : ∀ n, 0 ≤ p n) (hτ : Tendsto (fun n => L n * p n) atTop (𝓝 τ)) : 0 ≤ τ := by
  refine ge_of_tendsto hτ ?_
  filter_upwards [hl.eventually_gt_atTop 0] with n hn
  exact mul_nonneg hn.le (hp n)

/-- The truncated count `⌊L_N u⌋ - j_N` is asymptotic to `L_N u` when `j_N = o(L_N)`. -/
theorem band_geometric_count {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) {u : ℝ} (hu : 0 < u)
    {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ) / L n) atTop (𝓝 0)) :
    Tendsto (fun n => ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) / L n) atTop (𝓝 u) := by
  have hfloor : Tendsto (fun n => (⌊L n * u⌋₊ : ℝ) / L n) atTop (𝓝 u) := by
    have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hu.le).comp hl
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, mul_comm]
  have hlow : Tendsto (fun n => ((⌊L n * u⌋₊ : ℝ) - j n) / L n) atTop (𝓝 u) := by
    have h := hfloor.sub hj
    rw [sub_zero] at h
    exact h.congr fun n => (sub_div _ _ _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hfloor ?_ ?_
  · filter_upwards [hl.eventually_gt_atTop 0] with n hn
    refine div_le_div_of_nonneg_right ?_ hn.le
    have h : ⌊L n * u⌋₊ ≤ ⌊L n * u⌋₊ - j n + j n := le_tsub_add
    have h' : (⌊L n * u⌋₊ : ℝ) ≤ ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) + j n := by
      exact_mod_cast h
    linarith only [h']
  · filter_upwards [hl.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn.le

/-- Iterating the factor `1 - c p_N` over `⌊L_N u⌋ - j_N` steps, with truncated
subtraction, `L_N p_N → τ` and `j_N = o(L_N)`, gives `exp (-(c τ u))`.  The case
`τ = 0` and indices with `p_N = 0` are included.  The sign hypothesis on `p_N` is kept
for the calling convention; the limit does not need it. -/
theorem band_geometric {L p : ℕ → ℝ} {c u τ : ℝ} (hl : Tendsto L atTop atTop)
    (_hp : ∀ n, 0 ≤ p n) (hτ : Tendsto (fun n => L n * p n) atTop (𝓝 τ)) (hc : 0 < c)
    (hu : 0 < u) {j : ℕ → ℕ} (hj : Tendsto (fun n => (j n : ℝ) / L n) atTop (𝓝 0)) :
    Tendsto (fun n => (1 - c * p n) ^ (⌊L n * u⌋₊ - j n)) atTop
      (𝓝 (Real.exp (-(c * τ * u)))) := by
  have hratio := band_geometric_count hl hu hj
  have hbase : Tendsto (fun n => 1 - c * p n) atTop (𝓝 1) := by
    have h := ((band_geometric_rate hl hτ).const_mul c).const_sub 1
    rwa [mul_zero, sub_zero] at h
  have hslope : Tendsto (fun n => dslope Real.log 1 (1 - c * p n)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (dslope Real.log 1) 1 :=
      continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
    have h := hcont.tendsto.comp hbase
    rwa [dslope_same, Real.deriv_log, inv_one] at h
  have hexp := (Real.continuous_exp.tendsto _).comp
    ((hratio.mul hτ).mul (hslope.const_mul (-c)))
  rw [show u * τ * (-c * 1) = -(c * τ * u) by ring] at hexp
  refine hexp.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0, hbase.eventually_const_lt zero_lt_one]
    with n hn hpos
  have hlog : Real.log (1 - c * p n) =
      -(c * p n) * dslope Real.log 1 (1 - c * p n) := by
    have h := sub_smul_dslope Real.log 1 (1 - c * p n)
    rw [Real.log_one, sub_zero, smul_eq_mul] at h
    rw [← h]
    ring
  have hL : L n ≠ 0 := hn.ne'
  simp only [Function.comp_apply]
  rw [show ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) / L n * (L n * p n) *
      (-c * dslope Real.log 1 (1 - c * p n)) =
      ((⌊L n * u⌋₊ - j n : ℕ) : ℝ) * Real.log (1 - c * p n) by
        rw [hlog]; field_simp,
    Real.exp_nat_mul, Real.exp_log hpos]

end ParticleReview.Shrinking
