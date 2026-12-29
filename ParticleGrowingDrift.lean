module

public import ParticleGrowingRank
public import ParticleGrowingPrediction

/-! # Physical drift of the arbitrary-width record

At batch j+1 normalize the selected pool by 1-p. The deterministic
inflow uses the right endpoint of the cell. The ordered walk remains
on the selected boundary, while the leading prior integral uses the
original test by balance at the actual cut (G4.25, G4.43–45).
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) (ω : Noise M k) (j : ℕ)

def predictiveDrift (f : Point d → ℝ) : ℝ :=
  Real.sqrt (population n) * (prediction S k (live S k ω j) (ω.2 j).1 f -
    fluidLiveMean M (time k (j+1)) f)

theorem prediction_trim {f : Point d → ℝ} (hf : BB f) :
    let q := threshold S k ω j
    let P := refreshProduct M S.moves q f
    (1 - fraction k) * prediction S k (live S k ω j) (ω.2 j).1 f =
      recordMean S k ω j (cutTest M q P) + boundary S k ω j P := by
  intro q P
  rw [← surviving_eq_record_add_boundary, survivor_fraction, Nat.cast_succ,
    prediction_eq_average S k _ _ hf]
  let A := ∑ i, P (live S k ω j (survivor M k (live S k ω j) (ω.2 j).1 i))
  change ((↑(n-k.val : ℕ)+1:ℝ) / population n) * (A / (↑(n-k.val : ℕ)+1:ℝ)) = A / population n
  field_simp

def priorShift (M : Model d) (k : Width n) (j : ℕ) (q : ℝ) (f : Point d → ℝ) :=
  (r (time k j))⁻¹ * ((∫ x, cutTest M q f x ∂M.prior) -
    ∫ x, cutTest M (r (time k (j+1))) f x ∂M.prior)

/-- After removing the strict empirical fluctuation, the actual tied
survivors and the signed prior strip, only a quadratic error remains. -/
theorem drift_remainder (hrev : S.Reversible) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let q := threshold S k ω j
    let P := refreshProduct M S.moves q f
    let s := Real.sqrt (population n)
    |(1 - fraction k) * predictiveDrift S k ω j f -
      (centeredRecord S k ω j (cutTest M q P) +
        s * (boundary S k ω j P + priorShift M k j q f))| ≤
          s * ((q - r (time k (j+1))) ^ 2 / r (time k j) ^ 2 * C) := by
  intro q P s
  let a := r (time k (j+1))
  let b := r (time k j)
  have hp := prediction_trim S k ω j ⟨hf,C,hb⟩
  change (1 - fraction k) * _ = recordMean S k ω j (cutTest M q P) + boundary S k ω j P at hp
  have he : (1 - fraction k) * fluidLiveMean M (time k (j+1)) f =
      b⁻¹ * (∫ x, cutTest M a f x ∂M.prior) := by
    rw [← center_next, center_cut M k j (r_time_lt k j).le, inv_mul_eq_div]
  have h := abs_center_refresh_sub_prior_le S hrev k j q hf hb
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  conv_rhs => rw [← abs_of_nonneg (Real.sqrt_nonneg (population n)), ← abs_mul]
  apply le_of_eq
  congr 1
  rw [predictiveDrift, mul_left_comm, mul_sub (1 - fraction k), hp, he, centeredRecord,
    priorShift]
  dsimp only [s,b,a,P]
  ring

end ParticleReview.Growing
