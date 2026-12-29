module

public import ParticleFloorMoment
public import ParticleFloorRule

/-! # Removing the covariance floor with polynomially small error

One floor works at every moment order on the chosen horizon. Its failure
event includes the fit for the fractional birth. A coupling gives equality
of the two trajectories through that birth outside this event. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ H : ℝ}

/-- The finite-family input may choose a different exponent at each order. -/
def FloorEstimates (M : Model d) (κ H : ℝ) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ p : ℕ, 0 < p →
    ∃ θ : ℝ, Nonempty ((floorRule M κ m).FloorFamilyBounds H θ p)

theorem floor_failure_rate (hκ : 0 < κ) (hH : 0 ≤ H) (E : FloorEstimates M κ H) :
    ∃ m : ℝ, 0 < m ∧ ∀ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real
        (floorFailure M (floorRule M κ m) κ m n (completed n H)) ≤ C / population n ^ D := by
  let q := r H / 2
  have hq : 0 < q := half_pos (Real.exp_pos _)
  obtain ⟨m,hm,ht⟩ := floorRule_failure M hq hκ
  refine ⟨m,hm,fun D => ?_⟩
  by_cases hD : D = 0
  · subst D
    refine ⟨1,zero_le_one,fun n => ?_⟩
    rw [pow_zero,div_one]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  let p := 2*D
  have hp : 0 < p := by unfold p; omega
  let S := floorRule M κ m
  obtain ⟨_,⟨e⟩⟩ := E m hm p hp
  obtain ⟨K,hK,hb⟩ := S.floor_cutoff_moments hm (floorRule_floor M κ m) hH hp e
  obtain ⟨B,hB⟩ := ht D
  refine ⟨|B| + K^p/q^p,by positivity,fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let X := S.scaledCurrentCutoffSup n H
  let s := Real.sqrt (population n)
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hx : MemLp X p μ := (hb n).1
  have hlim : (∫ ω, ‖X ω‖ ^ p ∂μ) ≤ K^p := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hb n).2.1 p
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx.aestronglyMeasurable,
      ENNReal.toReal_natCast] at hh
    simp only [Real.rpow_natCast] at hh
    rwa [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'] at hh
  rw [add_div]
  refine (hB n (completed n H)).trans (add_le_add
    (div_le_div_of_nonneg_right (le_abs_self B) (by unfold population; positivity)) ?_)
  have hpow : s^p = population n ^ D := by
    unfold s p
    rw [pow_mul,Real.sq_sqrt (by unfold population; positivity)]
  rw [← hpow,le_div_iff₀ (pow_pos hs _),le_div_iff₀ (pow_pos hq _),mul_assoc,← mul_pow,mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (X ω)) p)
      (hx.integrable_norm_pow hp.ne') ((s*q)^p)).trans hlim)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hlo : S.currentMass n ω (completed n H) < q := hω
  apply pow_le_pow_left₀ (by positivity : 0 ≤ s*q)
  refine le_trans ?_ (le_abs_self (X ω))
  apply le_trans _ (S.le_scaledCurrentCutoffSup n ω (show H ∈ Icc 0 H from ⟨hH,le_rfl⟩))
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply le_trans _ (neg_le_abs _)
  unfold q at *
  linarith

end ParticleReview
