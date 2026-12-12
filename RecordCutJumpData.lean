module

public import RecordCutRawPath
public import FixedRecordPathTightness

/-! # Finite clocks of the physical record and moving cut in the proof of G5.24

The horizon includes the fractional last birth. A shell crossing at the horizon
removes its whole tied group there, while particles strictly below the final
shell contribute through the continuous part on the closed interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d m l a : ℕ} {H : ℝ}

abbrev HorizonRecord (n : ℕ) (H : ℝ) := Label n ⊕ Fin (completed n H + 1)

def horizonPosition (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    HorizonRecord n H → Point d
  | .inl i => live M.toSamplerData n ω 0 i
  | .inr j => birth M.toSamplerData n ω (j.val + 1)

def horizonWeight (n : ℕ) (H : ℝ) : HorizonRecord n H → C(ClockInterval H, ℝ)
  | .inl _ => ContinuousMap.const _ (1 / population n)
  | .inr j => ⟨fun t => cellPart n t j / population n, by unfold cellPart; fun_prop⟩

theorem measurable_horizonPosition (M : Model d) (n : ℕ) (k : HorizonRecord n H) :
    Measurable (fun ω => horizonPosition M n H ω k) := by
  cases k with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr j => exact measurable_birth _ n (j.val+1)

theorem recordAt_eq_horizonSum (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) (f : Point d → ℝ) :
    recordAt M n ω t f = ∑ k : HorizonRecord n H, horizonWeight n H k t * f (horizonPosition M n H ω k) := by
  classical
  have hk : completed n t < completed n H + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity)))
  rw [Fintype.sum_sum_type]
  change recordAt M n ω t f = (∑ i, (1 / population n) * f (live _ n ω 0 i)) +
    ∑ j : Fin (completed n H + 1), (cellPart n t j / population n) * f (birth _ n ω (j.val + 1))
  simp_rw [div_mul_eq_mul_div, one_mul]
  rw [← Finset.sum_div, ← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun j => cellPart n t j * f (birth M.toSamplerData n ω (j+1))), sum_cellPart n t.2.1 hk]
  simp only [recordAt, recordMean, liveMean]
  split_ifs with he
  · rw [he, zero_mul, add_zero]
    rfl
  · unfold population
    ring

/-- A record which stays inside the final shell is accounted for continuously.
Every remaining record uses its actual crossing time, including the right endpoint. -/
def recordShellClock (M : Model d) (hH : 0 ≤ H) (x : Point d) : ClockInterval H :=
  if M.mass x < r H then ⟨0, le_rfl, hH⟩ else projIcc 0 H hH (-Real.log (M.mass x))

theorem measurable_recordShellClock (M : Model d) (hH : 0 ≤ H) :
    Measurable (recordShellClock M hH) :=
  Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) measurable_const
    (continuous_projIcc.measurable.comp (Real.measurable_log.comp M.measurable_mass).neg)

theorem cutTest_eq_final_add_clock (M : Model d) (hH : 0 ≤ H)
    (t : ClockInterval H) (f : Point d → ℝ) (x : Point d) :
    cutTest M (r t) f x = cutTest M (r H) f x +
      if t < recordShellClock M hH x then f x else 0 := by
  by_cases h : M.mass x < r H
  · have ht : M.mass x < r t := h.trans_le (Real.exp_le_exp.mpr (neg_le_neg t.2.2))
    simp [cutTest, recordShellClock, h, ht, show ¬ t < (⟨0,le_rfl,hH⟩ : ClockInterval H) from not_lt.mpr t.2.1]
  · have hz : 0 < M.mass x := (Real.exp_pos _).trans_le (le_of_not_gt h)
    have hm : -Real.log (M.mass x) ∈ Icc 0 H := by
      constructor
      · have := Real.log_nonpos (by positivity : 0 ≤ M.mass x) (M.mass_lt_one x).le
        linarith
      · have hh : Real.log (r H) ≤ Real.log (M.mass x) := Real.log_le_log (Real.exp_pos _) (le_of_not_gt h)
        rw [r,Real.log_exp] at hh
        linarith
    have he : M.mass x < r t ↔ (t : ℝ) < -Real.log (M.mass x) := by
      rw [r, ← Real.log_lt_log_iff hz (Real.exp_pos _), Real.log_exp]
      constructor <;> intro hlt <;> linarith
    simp only [cutTest,recordShellClock,h,ite_false,projIcc_of_mem hH hm,zero_add,he]
    rfl

end NestedSampling
