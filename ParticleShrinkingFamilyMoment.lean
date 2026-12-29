module

public import ParticleFamilyMoments

/-! # A growing-horizon moment bound for one founding family

At record count x the conditional probability of the next family record
is at most x/(n+1). The rising factorial turns that linear bound into a
multiplicative factor 1+p/(n+1) at every event. The bound holds also
after extinction, since no new record can then join the family. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking

/-- The rising factorial of order p, including the empty product. -/
def rising : ℕ → ℝ → ℝ
  | 0, _ => 1
  | p+1, x => rising p x * (x + p)

theorem rising_one (p : ℕ) : rising p 1 = (p.factorial : ℝ) := by
  induction p with
  | zero => simp [rising]
  | succ p ih =>
    rw [rising, ih, Nat.factorial_succ]
    push_cast
    ring

theorem pow_le_rising (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ p ≤ rising p x := by
  induction p with
  | zero => simp [rising]
  | succ p ih =>
    rw [rising, pow_succ]
    exact mul_le_mul ih (le_add_of_nonneg_right (Nat.cast_nonneg _)) hx
      ((pow_nonneg hx _).trans ih)

theorem rising_nonneg (p : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rising p x :=
  (pow_nonneg hx _).trans (pow_le_rising p hx)

theorem rising_mono (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    rising p x ≤ rising p y := by
  induction p with
  | zero => simp [rising]
  | succ p ih =>
    rw [rising, rising]
    exact mul_le_mul ih (add_le_add_left h _) (by positivity) (rising_nonneg p (hx.trans h))

theorem continuous_rising (p : ℕ) : Continuous (rising p) := by
  induction p with
  | zero => exact continuous_const
  | succ p ih => exact ih.mul (continuous_id.add continuous_const)

theorem rising_increment (p : ℕ) (x : ℝ) :
    x * (rising p (x+1) - rising p x) = p * rising p x := by
  induction p with
  | zero => simp [rising]
  | succ p ih =>
    rw [rising, rising, Nat.cast_succ]
    linear_combination (x+1+p) * ih

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem integrable_family_rising (n k : ℕ) (a : Label n) (p : ℕ) :
    Integrable (fun ω => rising p (familyRecordCount S n k a ω)) (runLaw M.toSamplerData n) := by
  have hm := (measurable_familyRecordCount S n k a).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl
  apply Integrable.of_bound ((continuous_rising p).measurable.comp hm).aestronglyMeasurable
    (rising p (1 + k))
  refine ae_of_all _ fun ω => ?_
  obtain ⟨hl,hu⟩ := familyRecordCount_bounds S n k a ω
  have hx := zero_le_one.trans hl
  rw [Function.comp_apply, Real.norm_of_nonneg (rising_nonneg p hx)]
  exact rising_mono p hx hu

/-- Conditional on the deletion order, every survivor is equally likely
to seed the next record, regardless of the attempted transitions. -/
theorem condExp_family_rising (n k : ℕ) (a : Label n) (p : ℕ) :
    (runLaw M.toSamplerData n)[fun ω => rising p (familyRecordCount S n (k+1) a ω) |
      deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] fun ω =>
        let x := familyRecordCount S n k a ω
        rising p x + familySurvivorCount S n k a ω *
          (rising p (x+1) - rising p x) / (n+1:ℝ) := by
  let D := familyRecordCount S n k a
  let I := fun ω j => if survivorFamily S n k ω j = a then (1:ℝ) else 0
  let F := fun ω j => rising p (D ω + I ω j)
  have hD := (measurable_familyRecordCount S n k a).mono
    (completed_le_deletionSigma M.toSamplerData n k) le_rfl
  have hI : Measurable[deletionSigma M.toSamplerData n k] I :=
    (measurable_of_countable (fun x : Fin (n+1) → Label n => fun j =>
      if x j = a then (1:ℝ) else 0)).comp (measurable_survivorFamily S n k)
  have hF : Measurable[deletionSigma M.toSamplerData n k] F := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
    exact Measurable.of_eval fun j =>
      (continuous_rising p).measurable.comp (hD.add ((measurable_pi_apply j).comp hI))
  have hB (ω j) : |F ω j| ≤ rising p ((1+k:ℝ)+1) := by
    have hd : D ω ∈ Icc 1 (1+k : ℝ) := familyRecordCount_bounds S n k a ω
    have hi : I ω j ∈ Icc (0:ℝ) 1 := by dsimp [I]; split <;> norm_num
    have hn := add_nonneg (zero_le_one.trans hd.1) hi.1
    change |rising p (D ω + I ω j)| ≤ _
    rw [abs_of_nonneg (rising_nonneg p hn)]
    exact rising_mono p hn (add_le_add hd.2 hi.2)
  simp_rw [familyRecordCount_succ]
  refine (condExp_seedCode M n k F hF hB).trans ?_
  refine ae_of_all _ fun ω => ?_
  have he (j) : F ω j = rising p (D ω) + I ω j *
      (rising p (D ω+1) - rising p (D ω)) := by
    dsimp only [F, I]
    split <;> simp
  change (∑ j, F ω j) / (n+1 : ℝ) = rising p (D ω) +
    (∑ j, I ω j) * (rising p (D ω+1) - rising p (D ω)) / (n+1:ℝ)
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem family_rising_step (n k : ℕ) (a : Label n) (p : ℕ) :
    (∫ ω, rising p (familyRecordCount S n (k+1) a ω) ∂runLaw M.toSamplerData n) ≤
      (1 + p / (n+1:ℝ)) *
        ∫ ω, rising p (familyRecordCount S n k a ω) ∂runLaw M.toSamplerData n := by
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  rw [← integral_condExp hG, ← integral_const_mul]
  apply integral_mono_ae integrable_condExp ((integrable_family_rising S n k a p).const_mul _)
  filter_upwards [condExp_family_rising S n k a p] with ω hω
  rw [hω]
  let x := familyRecordCount S n k a ω
  have hx : 0 ≤ x := zero_le_one.trans (familyRecordCount_bounds S n k a ω).1
  have hs : familySurvivorCount S n k a ω ≤ x :=
    (familySurvivorCount_le_live S n k a ω).trans (familyLiveCount_le_record S n k a ω)
  have hi := sub_nonneg.mpr (rising_mono p hx (le_add_of_nonneg_right zero_le_one))
  have h := (mul_le_mul_of_nonneg_right hs hi).trans_eq (rising_increment p x)
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n+1:ℝ)))).trans_eq ?_
  dsimp only [x]
  ring

/-- The finite-step estimate retains the exact factor before exponentiation. -/
theorem family_rising_moment (n k : ℕ) (a : Label n) (p : ℕ) :
    (∫ ω, rising p (familyRecordCount S n k a ω) ∂runLaw M.toSamplerData n) ≤
      (p.factorial : ℝ) * (1 + p / (n+1:ℝ)) ^ k := by
  induction k with
  | zero => simp [familyRecordCount, rising_one]
  | succ k ih =>
    apply (family_rising_step S n k a p).trans
    exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + p / (n+1:ℝ))).trans_eq
      (by rw [pow_succ]; ring)

theorem family_moment (n k : ℕ) (a : Label n) (p : ℕ) :
    (∫ ω, familyRecordCount S n k a ω ^ p ∂runLaw M.toSamplerData n) ≤
      (p.factorial : ℝ) * Real.exp ((k : ℝ) * p / (n+1:ℝ)) := by
  apply (integral_mono (integrable_familyRecordCount_pow S n k a p)
    (integrable_family_rising S n k a p)
    (fun ω => pow_le_rising p (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1))).trans
  apply (family_rising_moment S n k a p).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_div_assoc, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm]
  exact Real.add_one_le_exp _

end ParticleReview.Shrinking
