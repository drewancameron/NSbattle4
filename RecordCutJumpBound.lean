module

public import RecordCutJumpData
public import MovingCutTimeModulus
public import HigherAtomMoments

/-! # G5.24. Jumps of the interpolated strict moving cut -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ} {H : ℝ}

/-- The signed jump is the negative contribution of the full boundary shell.
The record includes the fractional weight at a crossing inside an event cell. -/
def movingCutJump (M : Model d) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) : ℝ :=
  -Real.sqrt (population n) * recordAt M n ω t ({x | M.mass x = r t}.indicator f)

theorem tendsto_movingCutRecord_sub_jump (M : Model d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    Tendsto (movingCutRecord M n f ω) (𝓝[<] t)
      (𝓝 (movingCutRecord M n f ω t - movingCutJump M n f ω t)) := by
  have hc : Continuous (fun s : ClockInterval H => fluidLiveMean M s f) :=
    (continuous_fluidLiveMean_borel M hf hb).comp continuous_subtype_val
  have he : recordAt M n ω t (fun x => if M.mass x ≤ r t then f x else 0) =
      recordAt M n ω t (cutTest M (r t) f) +
      recordAt M n ω t ({x | M.mass x = r t}.indicator f) := by
    simp only [recordAt_eq_horizonSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_add]
    generalize horizonPosition M n H ω k = x
    rcases lt_trichotomy (M.mass x) (r t) with h | h | h
    · simp [cutTest,h,h.le,h.ne,Set.indicator]
    · simp [cutTest,h,Set.indicator]
    · simp [cutTest,h.not_ge,h.not_gt,h.ne',Set.indicator]
  have hl := ((tendsto_movingCut_recordAt_left M n ω hb t).sub
    hc.continuousWithinAt.tendsto).const_mul (Real.sqrt (population n))
  simp only [movingCutRecord, centeredRecord, fluidRecordMean_cutTest, movingCutJump]
  rw [he] at hl
  convert hl using 2
  · simp only [movingCutRecord, centeredRecord, fluidRecordMean_cutTest]
  ring

/-- The ceiling event is needed only for a nonzero fractional birth. -/
theorem recordAt_shell_le_historicalAtomMaximum (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (a : ℝ) :
    recordAt M n ω t ({x | M.mass x = a}.indicator 1) ≤
      historicalAtomMaximum M n ⌈population n * H⌉₊ ω := by
  have hN : 0 ≤ population n := by unfold population; positivity
  have hth := mul_le_mul_of_nonneg_left t.property.2 hN
  have hfl := Nat.floor_le (mul_nonneg hN t.property.1)
  simp only [recordAt]
  split_ifs with he
  · exact recordMean_le_historicalAtomMaximum M n _ ω
      ((Nat.floor_le_ceil _).trans (Nat.ceil_mono hth)) a
  · have hj : completed n t + 1 ≤ ⌈population n * H⌉₊ := by
      apply Nat.add_one_le_ceil_iff.mpr
      exact (lt_of_le_of_ne hfl (fun h => he (sub_eq_zero.mpr h.symm))).trans_le hth
    apply le_trans _ (recordMean_le_historicalAtomMaximum M n _ ω hj a)
    rw [recordMean_succ]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hN
    exact mul_le_of_le_one_left (indicator_nonneg (fun _ _ => zero_le_one) _)
      (Nat.self_sub_floor_lt_one _).le

theorem abs_movingCutJump_le (M : Model d) (n : ℕ) {f : Point d → ℝ}
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    |movingCutJump M n f ω t| ≤ B * (Real.sqrt (population n) *
      historicalAtomMaximum M n ⌈population n * H⌉₊ ω) := by
  have hB := (abs_nonneg _).trans (hb 0)
  rw [movingCutJump, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (recordAt_shell_le_historicalAtomMaximum M n ω t (r t)) hB)
  simp only [recordAt_eq_horizonSum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have hw : 0 ≤ horizonWeight n H k t := by
    cases k with
    | inl i => change 0 ≤ 1 / population n; unfold population; positivity
    | inr j =>
      change 0 ≤ cellPart n t j / population n
      exact div_nonneg (le_min zero_le_one (le_max_left _ _)) (by unfold population; positivity)
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ hw
  by_cases he : M.mass (horizonPosition M n H ω k) = r t
  · simpa [Set.indicator,he] using hb (horizonPosition M n H ω k)
  · simp [Set.indicator,he]

/-- Maximum over all candidate clocks. Records below the terminal shell
contribute the zero clock, where the boundary mass always vanishes. -/
def movingCutJumpMax (M : Model d) (hH : 0 ≤ H) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : HorizonRecord n H =>
    |movingCutJump M n f ω (recordShellClock M hH (horizonPosition M n H ω k))|

theorem movingCutJump_zero (M : Model d) (hH : 0 ≤ H) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) :
    movingCutJump M n f ω (⟨0,le_rfl,hH⟩ : ClockInterval H) = 0 := by
  rw [movingCutJump,recordAt_eq_horizonSum]
  simp [Set.indicator,r,fun x => (M.mass_lt_one x).ne]

theorem movingCutJumpMax_isGreatest (M : Model d) (hH : 0 ≤ H) (n : ℕ)
    (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    IsGreatest (range fun t : ClockInterval H => |movingCutJump M n f ω t|)
      (movingCutJumpMax M hH n f ω) := by
  let τ (k : HorizonRecord n H) := recordShellClock M hH (horizonPosition M n H ω k)
  let g k := |movingCutJump M n f ω (τ k)|
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  refine ⟨⟨τ k, hk.symm⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  by_cases he : ∃ i : HorizonRecord n H, M.mass (horizonPosition M n H ω i) = r t
  · obtain ⟨i, hi⟩ := he
    have hge : r H ≤ r t := Real.exp_le_exp.mpr (neg_le_neg t.property.2)
    have ht : τ i = t := by
      unfold τ recordShellClock
      rw [hi, ite_eq_right hge.not_gt, r, Real.log_exp, neg_neg, projIcc_of_mem hH t.property]
    exact (congrArg (fun u : ClockInterval H => |movingCutJump M n f ω u|) ht.symm).le.trans
      (Finset.le_sup' g (Finset.mem_univ i))
  · push Not at he
    have hz : movingCutJump M n f ω t = 0 := by
      rw [movingCutJump,recordAt_eq_horizonSum]
      simp [Set.indicator,he]
    dsimp only
    rw [hz,abs_zero]
    exact (abs_nonneg _).trans_eq hk.symm

theorem measurable_movingCutJumpMax (M : Model d) (hH : 0 ≤ H) (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) : Measurable (movingCutJumpMax M hH n f) := by
  let τ (k : HorizonRecord n H) ω := recordShellClock M hH (horizonPosition M n H ω k)
  let g k ω := |movingCutJump M n f ω (τ k ω)|
  have hg (k) : Measurable (g k) := by
    have ht : Measurable (τ k) :=
      (measurable_recordShellClock M hH).comp (measurable_horizonPosition M n k)
    have hr : Measurable (fun ω => r (τ k ω)) := Real.measurable_exp.comp ht.subtype_val.neg
    simp only [g,movingCutJump,recordAt_eq_horizonSum]
    refine continuous_abs.measurable.comp ?_
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    have hi := measurable_horizonPosition M n (H := H) i
    exact ((horizonWeight n H i).continuous.measurable.comp ht).mul
      ((hf.comp hi).indicator (measurableSet_eq_fun (M.measurable_mass.comp hi) hr))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hg i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

theorem movingCutJumpMax_moment (M : Model d) (hH : 0 ≤ H) (n p : ℕ) (hp : 0 < p)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let μ := runLaw M.toSamplerData n
    let A := fun ω => Real.sqrt (population n) * historicalAtomMaximum M n ⌈population n * H⌉₊ ω
    MemLp (movingCutJumpMax M hH n f) p μ ∧
      lpNorm (movingCutJumpMax M hH n f) p μ ≤ B * lpNorm A p μ := by
  intro μ A
  have ha : MemLp A p μ := (lpNorm_scaled_historicalAtomMaximum_le_order M n p hp hH).1
  have hd (ω) : ‖movingCutJumpMax M hH n f ω‖ ≤ (B • A) ω := by
    obtain ⟨t, ht⟩ := (movingCutJumpMax_isGreatest M hH n f ω).1
    rw [← ht, Real.norm_eq_abs, abs_abs]
    exact abs_movingCutJump_le M n hb ω t
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨(ha.const_smul B).mono' (measurable_movingCutJumpMax M hH n hf).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real (ha.const_smul B) hd).trans_eq ?_⟩
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hB]
  rfl

/-- The maximum jump vanishes on the actual row laws at every positive
integer order, in particular at all the even orders in G5.24. -/
theorem tendsto_lpNorm_movingCutJumpMax (M : Model d) (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => lpNorm (movingCutJumpMax M hH n f) p (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (movingCutJumpMax_moment M hH n p hp hf hb).2)
    (by simpa using (tendsto_lpNorm_scaled_historicalAtomMaximum_order M p hp hH).const_mul B)

end NestedSampling
