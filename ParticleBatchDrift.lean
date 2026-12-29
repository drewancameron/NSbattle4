module

public import ParticleBatchRank
public import ParticleBatchSource

/-! # Physical drift of the two-death record

At batch k+1 normalize the selected pool by 1-p. The deterministic
inflow uses the right endpoint of the cell. The ordered walk remains
on the selected boundary, while the leading prior integral uses the
original test by balance at the actual cut (G4.25, G4.43–45).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (n : ℕ) (ω : Noise M n) (k : ℕ)

def predictiveDrift (f : Point d → ℝ) : ℝ :=
  Real.sqrt (population (n+1)) * (prediction S (live S n ω k) (ω.2 k).1 f -
    fluidLiveMean M (time n (k+1)) f)

/-- The exact grid recursion with initialization and both innovations
of each completed batch. The drift weights are p rather than Δ. -/
theorem centeredRecord_eq_source_add_drift (f : Point d → ℝ) :
    centeredRecord S n ω k f = sourceNumerator S n f k ω / Real.sqrt (population (n+1)) +
      fraction n * ∑ j ∈ Finset.range k, predictiveDrift S n ω j f := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  induction k with
  | zero =>
    simp only [centeredRecord, recordMean, center, sourceNumerator, Finset.range_zero,
      Finset.sum_empty, add_zero, mul_zero, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Label, Fintype.card_fin, nsmul_eq_mul]
    rw [show (↑(n+1+2 : ℕ) : ℝ) = population (n+1) by simp [population]]
    field_simp
    rw [Real.sq_sqrt hN.le]
  | succ k ih =>
    have he : sourceNumerator S n f (k+1) ω =
        sourceNumerator S n f k ω + innovation S n k f ω := by
      rw [sourceNumerator, sourceNumerator, Finset.sum_range_succ]
      exact (add_assoc ..).symm
    rw [he, Finset.sum_range_succ, mul_add, add_div, add_right_comm, ← add_assoc, ← ih]
    rw [centeredRecord, centeredRecord, recordMean_succ, center_succ, predictiveDrift,
      innovation, fraction]
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring

theorem prediction_trim (f : Point d → ℝ) :
    let q := threshold S n ω k
    let P := refreshProduct M S.moves q f
    (1 - fraction n) * prediction S (live S n ω k) (ω.2 k).1 f =
      recordMean S n ω k (cutTest M q P) + boundary S n ω k P := by
  intro q P
  rw [← surviving_eq_record_add_boundary, survivor_fraction, Nat.cast_succ, prediction]
  let A := ∑ i, P (live S n ω k (survivor M (live S n ω k) (ω.2 k).1 i))
  change ((n+1:ℝ) / population (n+1)) * (A / (n+1:ℝ)) = A / population (n+1)
  field_simp

def priorShift (M : Model d) (n k : ℕ) (q : ℝ) (f : Point d → ℝ) :=
  (r (time n k))⁻¹ * ((∫ x, cutTest M q f x ∂M.prior) -
    ∫ x, cutTest M (r (time n (k+1))) f x ∂M.prior)

/-- After removing the strict empirical fluctuation, the actual tied
survivors and the signed prior strip, only a quadratic error remains. -/
theorem drift_remainder (hrev : S.Reversible) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let q := threshold S n ω k
    let P := refreshProduct M S.moves q f
    let s := Real.sqrt (population (n+1))
    |(1 - fraction n) * predictiveDrift S n ω k f -
      (centeredRecord S n ω k (cutTest M q P) +
        s * (boundary S n ω k P + priorShift M n k q f))| ≤
          s * ((q - r (time n (k+1))) ^ 2 / r (time n k) ^ 2 * C) := by
  intro q P s
  let a := r (time n (k+1))
  let b := r (time n k)
  have hp := prediction_trim S n ω k f
  change (1 - fraction n) * _ = recordMean S n ω k (cutTest M q P) + boundary S n ω k P at hp
  have he : (1 - fraction n) * fluidLiveMean M (time n (k+1)) f =
      b⁻¹ * (∫ x, cutTest M a f x ∂M.prior) := by
    rw [← center_next, center_cut M n k (r_time_lt n k).le, inv_mul_eq_div]
  have h := abs_center_refresh_sub_prior_le S hrev n k q hf hb
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  conv_rhs => rw [← abs_of_nonneg (Real.sqrt_nonneg (population (n+1))), ← abs_mul]
  apply le_of_eq
  congr 1
  rw [predictiveDrift, mul_left_comm, mul_sub (1 - fraction n), hp, he, centeredRecord,
    priorShift]
  dsimp only [s,b,a,P]
  ring

end ParticleReview.Batch
