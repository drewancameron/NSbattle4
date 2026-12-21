module

public import ParticleFamilyRecord
public import ParticleTotalStep

/-! # G3. Completed totals by founder

At event k+1 the old family keeps the exact deletion weight. The new
member contributes to its seed's family, even after a successful move.
The predicted mark used in the control averages all N−1 surviving labels
before the seed is drawn.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Indicator that the victim at event k+1 belongs to family a. -/
def familyLoss (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  if family S n ω k (victimLabel S n k ω) = a then 1 else 0

/-- Survivor mean of the mark, including all ties except the deleted label. -/
def survivorMean (n k : ℕ) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) : ℝ :=
  (∑ j : Fin (n+1), g (S.live n ω k ((victimLabel S n k ω).succAbove j))) / (n+1:ℝ)

/-- N times the family's contribution to the exact completed marked total. -/
def familyTotal (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, population n * eventWeight n (j+1) *
    familyLoss S n j a ω * g (S.deleted n ω (j+1))) +
    remainingWeight n k * familyLive S n k a ω g

/-- Corrected total score in the same founder coordinates as the cut score. -/
def totalScore (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) : ℝ :=
  familyTotal S n k a ω g - S.liveMean n ω 0 g -
    ∑ j ∈ Finset.range k, survivorMean S n j ω g *
      (familyTotal S n (j+1) a ω (fun _ => 1) - familyTotal S n j a ω (fun _ => 1))

theorem familyTotal_zero (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) :
    familyTotal S n 0 a ω g = g (ω.1 a) := by
  simp [familyTotal, familyLive_zero, remainingWeight]

theorem totalScore_zero (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) :
    totalScore S n 0 a ω g = g (ω.1 a) - S.liveMean n ω 0 g := by
  simp [totalScore, familyTotal_zero]

theorem familyTotal_succ_sub (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (g : Point d → ℝ) :
    familyTotal S n (k+1) a ω g - familyTotal S n k a ω g =
      (population n * eventWeight n (k+1) - remainingWeight n k) *
        familyLoss S n k a ω * g (S.deleted n ω (k+1)) +
      remainingWeight n (k+1) * familyIncrement S n k a ω * g (S.birth n ω (k+1)) -
      eventWeight n (k+1) * familySurvivor S n k a ω g := by
  rw [familyTotal, familyTotal, Finset.sum_range_succ, familyLive_succ, familyLive_eq S n k]
  simp only [familyLoss, eventWeight, Nat.add_sub_cancel]
  ring

/-- Exact unit-mass identity, coordinate by coordinate on every stream. -/
theorem familyTotal_one_succ_sub (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyTotal S n (k+1) a ω (fun _ => 1) - familyTotal S n k a ω (fun _ => 1) =
      (population n * eventWeight n (k+1) - remainingWeight n k) * familyLoss S n k a ω +
      remainingWeight n (k+1) * familyIncrement S n k a ω -
      eventWeight n (k+1) * familySurvivorCount S n k a ω := by
  simp only [familyTotal_succ_sub, familySurvivor, familySurvivorCount, mul_one]

theorem totalScore_succ_sub (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (g : Point d → ℝ) :
    totalScore S n (k+1) a ω g - totalScore S n k a ω g =
      (population n * eventWeight n (k+1) - remainingWeight n k) * familyLoss S n k a ω *
        (g (S.deleted n ω (k+1)) - survivorMean S n k ω g) +
      remainingWeight n (k+1) * familyIncrement S n k a ω *
        (g (S.birth n ω (k+1)) - survivorMean S n k ω g) -
      eventWeight n (k+1) * (familySurvivor S n k a ω g -
        survivorMean S n k ω g * familySurvivorCount S n k a ω) := by
  rw [totalScore, totalScore, Finset.sum_range_succ, familyTotal_one_succ_sub]
  linear_combination familyTotal_succ_sub S n k a ω g

theorem sum_familyTotal (n k : ℕ) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) :
    (∑ a, familyTotal S n k a ω g) / population n = gridTotal S g n ω k := by
  have hp : 0 < population n := by unfold population; positivity
  unfold familyTotal gridTotal
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, add_div,
    mul_div_assoc, sum_familyLive, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [familyLoss, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

theorem sum_familyTotal_one (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, familyTotal S n k a ω (fun _ => 1) = population n := by
  have hp : 0 < population n := by unfold population; positivity
  have h := (div_eq_iff hp.ne').mp (sum_familyTotal S n k ω (fun _ => 1))
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  simpa [gridTotal, RefreshSchedule.liveMean, Label, hn, sum_eventWeight] using h

/-- The correction at every event has aggregate zero. -/
theorem sum_totalScore (n k : ℕ) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) :
    (∑ a, totalScore S n k a ω g) / population n = gridTotal S g n ω k - S.liveMean n ω 0 g := by
  have hp : 0 < population n := by unfold population; positivity
  unfold totalScore
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (γ := Label n)
    (s := Finset.univ) (t := Finset.range k)]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, sum_familyTotal_one, sub_self, mul_zero,
    Finset.sum_const_zero, sub_zero, sub_div, sum_familyTotal]
  have hc : (Finset.univ : Finset (Label n)).card = n+2 := by simp [Label]
  rw [Finset.sum_const, nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_ofNat]
  change _ - population n * _ / population n = _
  rw [mul_div_cancel_left₀ _ hp.ne']

theorem survivorMean_const (n k : ℕ) (ω : Noise M.toSamplerData n) (c : ℝ) :
    survivorMean S n k ω (fun _ => c) = c := by
  simp [survivorMean, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]

/-- Exact cancellation on constant marks, including the full unit-mass path. -/
theorem totalScore_const (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (c : ℝ) :
    totalScore S n k a ω (fun _ => c) = 0 := by
  induction k with
  | zero =>
    rw [totalScore_zero]
    simp [RefreshSchedule.liveMean, Label, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+2 ≠ 0)]
  | succ k ih =>
    have he : familySurvivor S n k a ω (fun _ => c) = c * familySurvivorCount S n k a ω := by
      rw [familySurvivor, familySurvivorCount, mul_comm, Finset.sum_mul]
    simpa only [ih, survivorMean_const, he, sub_self, mul_zero, add_zero, sub_zero] using
      totalScore_succ_sub S n k a ω (fun _ => c)

end ParticleReview
