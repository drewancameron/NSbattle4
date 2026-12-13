module

public import EvidenceWithinRunEstimator

/-! # Terminal-index stability of the empirical grid response and variance

On a common initial cloud all cuts, transitions and forcing increments agree
at shared event indices. Changing the endpoint changes the continuation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d n k l j : ℕ} {U : ℝ}

theorem abs_empiricalReplacementTest_sub_le (M : Model d) (X : Label n → Point d)
    (a : ℝ) {f g : Point d → ℝ} {B : ℝ} (h : ∀ x, |f x - g x| ≤ B) (x : Point d) :
    |empiricalReplacementTest M X a f x - empiricalReplacementTest M X a g x| ≤ B := by
  have he (m : ℕ) : (empiricalAttemptTest M X a)^[m] (fun y => f y - g y) =
      fun y => ((empiricalAttemptTest M X a)^[m] f) y - ((empiricalAttemptTest M X a)^[m] g) y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      funext y
      simp only [Function.iterate_succ_apply', ih, empiricalAttemptTest, mul_sub,
        Finset.sum_sub_distrib]
      ring
  have hb := abs_empiricalReplacementTest_le M X a (f := fun y => f y - g y) h x
  unfold empiricalReplacementTest at hb ⊢
  rw [he] at hb
  exact hb

/-- The m extra cells contribute at most exp(m/N) m/N at the shorter
endpoint. Each of the q common steps multiplies the bound by at most 1+1/N. -/
private theorem correction_extra_cells (M : Model d) (X : Label n → Point d)
    (m q j : ℕ) (x : Point d) :
    |empiricalGridCorrection M X (m+q) j x - empiricalGridCorrection M X q j x| ≤
      Real.exp (((m:ℝ)+q)/population n) * (m/population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hstep : 1 + 1 / population n ≤ Real.exp (1 / population n) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  induction q generalizing j x with
  | zero =>
    simp only [empiricalGridCorrection, sub_zero, Nat.cast_zero, add_zero]
    refine (abs_empiricalGridCorrection_le M X m j x).trans ?_
    have he := pow_le_pow_left₀ (by positivity) hstep m
    rw [← Real.exp_nat_mul, mul_one_div] at he
    have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(m / population n)))
      (Real.exp_pos (m / population n)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ha
    linarith
  | succ q ih =>
    let B := Real.exp (((m:ℝ)+q)/population n) * (m/population n)
    have hB : 0 ≤ B := by unfold B; positivity
    have hh : 0 < 1 / population n := by positivity
    have hnext : (1 + 1 / population n) * B ≤
        Real.exp (((m:ℝ)+(q+1:ℕ))/population n) * (m/population n) := by
      refine (mul_le_mul_of_nonneg_right hstep hB).trans_eq ?_
      unfold B
      rw [← mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf
    refine le_trans ?_ hnext
    rw [add_mul, one_mul]
    simp only [Nat.add_succ, empiricalGridCorrection]
    split
    · rw [add_sub_add_comm, add_sub_add_left_eq_sub, ← mul_sub]
      refine (abs_add_le ..).trans (add_le_add (ih (j+1) x) ?_)
      rw [abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left
        (abs_empiricalReplacementTest_sub_le M X _ (ih (j+1)) x) hh.le
    · exact (ih (j+1) x).trans (le_add_of_nonneg_right (mul_nonneg hh.le hB))

/-- The response is Lipschitz in terminal grid time uniformly in all
earlier events and all points. The two prefixes need only agree initially. -/
theorem abs_empiricalGridResponse_horizon_sub_le (M : Model d)
    (p : EvidencePrefix d n k) (q : EvidencePrefix d n l) (hX : p.1 = q.1)
    (hk : (k:ℝ)/population n ≤ U) (hl : (l:ℝ)/population n ≤ U)
    (hj : j ≤ min k l) (x : Point d) :
    |empiricalGridResponse M n k p j x - empiricalGridResponse M n l q j x| ≤
      Real.exp U * |(k:ℝ)/population n - (l:ℝ)/population n| := by
  wlog hkl : l ≤ k generalizing k l
  · rw [abs_sub_comm, abs_sub_comm ((k:ℝ)/population n)]
    exact this q p hX.symm hl hk (by rwa [min_comm]) (le_of_not_ge hkl)
  have hN : 0 < population n := by unfold population; positivity
  have hjl := hj.trans (min_le_right _ _)
  have hjk := hjl.trans hkl
  have htime : ((k:ℝ)-l)/population n = |(k:ℝ)/population n - (l:ℝ)/population n| := by
    rw [sub_div, abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hkl) hN.le))]
  unfold empiricalGridResponse
  rw [add_sub_add_left_eq_sub, hX, show k-j = k-l+(l-j) by omega]
  refine (correction_extra_cells M q.1 (k-l) (l-j) j x).trans ?_
  rw [Nat.cast_sub hkl, Nat.cast_sub hjl, htime]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans ?_ hk)) (abs_nonneg _)
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) hN.le

/-- Bound a change of terminal index in an initial term plus a grid variance sum. -/
theorem grid_sum_change {A B N : ℝ} (hN : 0 < N) (hA : 0 ≤ A)
    (f g : ℕ → ℝ) (hkl : l ≤ k) (hl : (l:ℝ)/N ≤ U)
    (hcommon : ∀ j ≤ l, |f j - g j| ≤ A * |(k:ℝ)/N - (l:ℝ)/N|)
    (hextra : ∀ j ≤ k, |f j| ≤ B) :
    |(f 0 + (∑ j ∈ Finset.range k, f j)/N) - (g 0 + (∑ j ∈ Finset.range l, g j)/N)| ≤
      ((1+U)*A + B) * |(k:ℝ)/N - (l:ℝ)/N| := by
  let D := |(k:ℝ)/N - (l:ℝ)/N|
  have hD : 0 ≤ D := abs_nonneg _
  have h1 : |(∑ j ∈ Finset.range l, f j) - ∑ j ∈ Finset.range l, g j| ≤
      (l:ℝ) * (A*D) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j hj => hcommon j (Finset.mem_range.mp hj).le)).trans_eq (by simp [D]))
  have h2 : |∑ j ∈ Finset.Ico l k, f j| ≤ ((k:ℝ)-l)*B := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j hj => hextra j (Finset.mem_Ico.mp hj).2.le)).trans_eq
        (by simp [Nat.card_Ico, Nat.cast_sub hkl]))
  rw [add_sub_add_comm, ← sub_div, ← Finset.sum_range_add_sum_Ico f hkl, add_sub_right_comm
    (∑ j ∈ Finset.range l, f j)]
  refine (abs_add_le ..).trans ((add_le_add (d := ((l:ℝ)*(A*D) + ((k:ℝ)-l)*B) / N) (hcommon 0 (Nat.zero_le _)) ?_).trans ?_)
  · rw [abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add h1 h2)) hN.le
  · have he : ((k:ℝ)-l)/N = D := by
      unfold D
      rw [sub_div, abs_of_nonneg (sub_nonneg.mpr
        (div_le_div_of_nonneg_right (by exact_mod_cast hkl) hN.le))]
    change A*D + ((l:ℝ)*(A*D) + ((k:ℝ)-l)*B) / N ≤ ((1+U)*A + B) * D
    calc
      _ = A*D + (l:ℝ)/N * (A*D) + ((k:ℝ)-l)/N * B := by ring
      _ ≤ A*D + U * (A*D) + D * B := by rw [he]; gcongr
      _ = _ := by ring

private theorem prefix_variance_grid_eq (M : Model d) (ω : Noise M.toSamplerData n)
    (hj : j ≤ k) (f : Point d → ℝ) :
    prefixLiveVariance (recordedEvidencePrefix M.toSamplerData n k ω) j f =
      recordedLiveVariance M n ω ((j:ℝ)/population n) f := by
  rw [prefixLiveVariance_eq _ _ hj, recordedLiveVariance, completed_grid]

/-- Pathwise Lipschitz estimate on every bounded terminal-time interval.
The initial cloud and all overlapping post-replacement clouds are the
same on the two physical prefixes, including when positions coincide. -/
theorem withinRunEvidenceVariance_horizon_bound (M : Model d) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (k l : ℕ),
      (k:ℝ)/population n ≤ U → (l:ℝ)/population n ≤ U →
      |withinRunEvidenceVariance M n k (recordedEvidencePrefix M.toSamplerData n k ω) -
       withinRunEvidenceVariance M n l (recordedEvidencePrefix M.toSamplerData n l ω)| ≤
        C*|(k:ℝ)/population n-(l:ℝ)/population n| := by
  let E := Real.exp U
  have hE : 0 < E := Real.exp_pos _
  refine ⟨(1+U)*(4*E*E) + (E*E+E*E), by positivity, ?_⟩
  intro n ω k l hk hl
  wlog hkl : l ≤ k generalizing k l
  · rw [abs_sub_comm, abs_sub_comm ((k:ℝ)/population n)]
    exact this l k hl hk (le_of_not_ge hkl)
  let p := recordedEvidencePrefix M.toSamplerData n k ω
  let q := recordedEvidencePrefix M.toSamplerData n l ω
  let F := empiricalGridResponse M n k p
  let G := empiricalGridResponse M n l q
  have hf (j x) : |F j x| ≤ E :=
    (abs_empiricalGridResponse_le M n k p j x).trans (Real.exp_le_exp.mpr hk)
  have hg (j x) : |G j x| ≤ E :=
    (abs_empiricalGridResponse_le M n l q j x).trans (Real.exp_le_exp.mpr hl)
  refine grid_sum_change (by unfold population; positivity : 0 < population n) (by positivity)
    (fun j => prefixLiveVariance p j (F j)) (fun j => prefixLiveVariance q j (G j))
    hkl hl ?_ ?_
  · intro j hj
    let s := (j:ℝ)/population n
    let D := |(k:ℝ)/population n - (l:ℝ)/population n|
    have hdiff (x) : |F j x - G j x| ≤ E * D :=
      abs_empiricalGridResponse_horizon_sub_le M p q rfl hk hl (le_min (hj.trans hkl) hj) x
    have hm := abs_recordedLiveMean_le M n ω s (f := fun x => |F j x - G j x|)
      (fun x => (abs_abs _).trans_le (hdiff x))
    rw [show prefixLiveVariance p j (F j) = _ from prefix_variance_grid_eq M ω (hj.trans hkl) _,
      show prefixLiveVariance q j (G j) = _ from prefix_variance_grid_eq M ω hj _, mul_assoc (4*E) E]
    exact (abs_recordedLiveVariance_sub_le M n ω s (hf j) (hg j)).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) (by positivity))
  · intro j hj
    let s := (j:ℝ)/population n
    rw [show prefixLiveVariance p j (F j) = _ from prefix_variance_grid_eq M ω hj _]
    unfold recordedLiveVariance testCov
    refine (abs_sub ..).trans (add_le_add (abs_recordedLiveMean_le M n ω s (fun x => ?_)) ?_)
    · rw [abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (hf j x)
    · rw [abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (abs_recordedLiveMean_le M n ω s (hf j))

end NestedSampling
