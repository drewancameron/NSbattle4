module

public import ParticleTimeMomentSupportLaplace
public import ParticleTimeMomentExponent
public import ParticleTimeMomentProjection

/-! # Unbounded upper support of the mesh rank law

The Laplace exponent grows sublinearly. Thus a strictly positive mass
of the limiting rank law exceeds any proposed finite upper bound.
The rank contribution to the limiting endpoint variance is strictly
positive, including above the critical dimension. To identify that law
with the time limit use a minimizer satisfying `M.V x = 0`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {u p ρ : ℝ}

/-- No finite upper bound holds almost surely, for any positive
mesh weight and any positive power of the population-scaled ranks. -/
theorem meshRankLaw_unbounded (hu : 0 < u) (hp : 0 < p) (B : ℝ) :
    0 < (meshRankLaw M hu hp : Measure ℝ) (Ioi B) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  obtain ⟨a,hap,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop hp).eventually_ge_atTop (2 * (B+1)))).exists
  have hab : B + 1 ≤ a^p / 2 := by linarith only [ha]
  have hc := (meshExponent_sublinear M x).const_mul a
  rw [mul_zero] at hc
  obtain ⟨k,hk,hq⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hc.eventually_lt_const (show 0 < u/4 by positivity))).exists
  rw [← mul_div_assoc,div_lt_iff₀ (Nat.cast_pos.mpr hk)] at hq
  by_contra! h
  have hlim : ∀ᵐ z ∂(meshRankLaw M hu hp : Measure ℝ), z ≤ B := by
    rw [ae_iff]
    simp only [not_le]
    exact nonpos_iff_eq_zero.mp h
  have hb := exp_le_exp.mp (meshRankLaw_laplace_bound M hx hu hp hap.le
    (Nat.cast_nonneg k) hab hlim)
  linarith only [hq,hb]

/-- This variance is finite by `meshRankLaw_memLp`. -/
theorem meshRankLaw_variance_pos (hr : 0 < ρ) (hp : 0 < p) (hp1 : p ≤ 1) :
    0 < variance id (meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ) := by
  let A := (meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ)
  refine lt_of_le_of_ne (variance_nonneg _ _) fun he => ?_
  have h := ae_eq_integral_of_variance_eq_zero (meshRankLaw_memLp M hr hp hp1) he.symm
  exact (meshRankLaw_unbounded M (meshMass_pos M hr) hp (∫ z, id z ∂A)).ne'
    (measure_mono_null (fun z hz => (show (∫ z, id z ∂A) < z from hz).ne') (ae_iff.mp h))

/-- The limiting time law is nondegenerate even in the regime where
the Gaussian evidence contribution disappears. -/
theorem meshEndpointLaw_variance_pos (x : Point d) (hr : 0 < ρ) (hdim : 4*M.b ≤ (d:ℝ)) :
    0 < variance id (meshEndpointLaw M x hr : Measure ℝ) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : peakExponent M ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hdim,hd])
  rw [(meshEndpointLaw_moments M x hr hdim).2.2]
  refine add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (meshPeakCoefficient_pos M x))
    (meshRankLaw_variance_pos M hr (peakExponent_pos M) hp)) ?_
  split
  · exact div_nonneg (lateVariance_pos M).le (sq_nonneg _)
  · exact le_rfl

end ParticleReview.Shrinking
