module

public import RefreshGaussianRows

/-! # Exact completed evidence and uncapped strict stopping under a schedule -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def deadSum (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * M.likelihood (S.deleted n ω (i+1))

def liveRemainder (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  remainingWeight n k * S.liveMean n ω k M.likelihood

def total (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  S.deadSum n ω k + S.liveRemainder n ω k

def stopExists (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ S.liveRemainder n ω k < δ * S.deadSum n ω k

def stopTime (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : Option ℕ := by
  classical
  exact if h : S.stopExists n ω δ then some (Nat.find h) else none

def stopIndex (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) : ℕ :=
  (S.stopTime n ω δ).getD 0

/-- The same uncapped crossing exists on every noise stream. -/
theorem stopExists_of_pos (n : ℕ) (ω : Noise M.toSamplerData n) {δ : ℝ} (hδ : 0 < δ) :
    S.stopExists n ω δ := by
  have step (k : ℕ) : 0 < eventWeight n (k+1) * M.likelihood (S.deleted n ω (k+1)) :=
    mul_pos (eventWeight_succ_pos n k) (Real.exp_pos _)
  have mono : Monotone (S.deadSum n ω) := monotone_nat_of_le_succ fun k => by
    rw [deadSum, deadSum, Finset.sum_range_succ]
    linarith [step k]
  have first : 0 < S.deadSum n ω 1 := by
    simpa [deadSum] using step 0
  have htarget := mul_pos hδ first
  obtain ⟨j, hj⟩ := exists_nat_gt (-(Real.log (δ * S.deadSum n ω 1) * (n+2 : ℝ)))
  let k := j+1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hweight : remainingWeight n k < δ * S.deadSum n ω 1 := by
    unfold remainingWeight
    conv_rhs => rw [← Real.exp_log htarget]
    apply Real.exp_lt_exp.mpr
    apply (div_lt_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    dsimp [k]
    push_cast
    linarith
  have bound (x : Point d) : M.likelihood x ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith [M.V_nonneg x]) _))
  have havg : S.liveMean n ω k M.likelihood ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    calc
      _ ≤ ∑ _ : Label n, (1 : ℝ) := Finset.sum_le_sum fun i _ => bound _
      _ = _ := by simp [Label]
  exact ⟨k, hk, calc
    S.liveRemainder n ω k ≤ remainingWeight n k := by
      exact mul_le_of_le_one_right (Real.exp_pos _).le havg
    _ < δ * S.deadSum n ω 1 := hweight
    _ ≤ δ * S.deadSum n ω k := mul_le_mul_of_nonneg_left (mono hk) hδ.le⟩

theorem stopIndex_spec (n : ℕ) (ω : Noise M.toSamplerData n) {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ S.stopIndex n ω δ ∧ S.liveRemainder n ω (S.stopIndex n ω δ) <
      δ * S.deadSum n ω (S.stopIndex n ω δ) := by
  classical
  have h := S.stopExists_of_pos n ω hδ
  simpa only [stopIndex, stopTime, dite_eq_left h, Option.getD_some] using Nat.find_spec h

/-- The hit occurs by k iff one of the first k completed events qualifies. -/
theorem stopIndex_le_iff (n : ℕ) (ω : Noise M.toSamplerData n) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    S.stopIndex n ω δ ≤ k ↔ ∃ j ∈ Set.Icc 1 k, S.liveRemainder n ω j < δ * S.deadSum n ω j := by
  constructor
  · intro h
    exact ⟨_, ⟨(S.stopIndex_spec n ω hδ).1,h⟩,(S.stopIndex_spec n ω hδ).2⟩
  · rintro ⟨j,⟨hj,hjk⟩,hlt⟩
    classical
    have h := S.stopExists_of_pos n ω hδ
    simpa only [stopIndex, stopTime, dite_eq_left h, Option.getD_some] using
      (Nat.find_min' h (m := j) ⟨hj,hlt⟩).trans hjk

theorem measurable_stopIndex (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun ω => S.stopIndex n ω δ) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  apply measurable_of_Iic
  intro k
  have he : (fun ω => S.stopIndex n ω δ) ⁻¹' Set.Iic k =
      ⋃ j ∈ Set.Icc 1 k, {ω | S.liveRemainder n ω j < δ * S.deadSum n ω j} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_Iic, S.stopIndex_le_iff n ω hδ, Set.mem_iUnion,Set.mem_ofPred_eq, exists_prop]
  rw [he]
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro j _
  have hd : Measurable (fun ω => S.deadSum n ω j) :=
    Finset.measurable_fun_sum _ fun i _ => (hL.comp (S.measurable_deleted n (i+1))).const_mul _
  have hr : Measurable (fun ω => S.liveRemainder n ω j) :=
    ((Finset.measurable_fun_sum _ fun i _ =>
      hL.comp ((measurable_pi_apply i).comp (S.measurable_live n j))).div_const _).const_mul _
  exact measurableSet_lt hr (hd.const_mul _)

variable (M)

theorem gaussian_deadSum (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gaussian M).deadSum n ω k = NestedSampling.deadSum M.toSamplerData n ω k := by
  simp only [deadSum, NestedSampling.deadSum, gaussian_deleted]
  rfl

theorem gaussian_liveRemainder (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gaussian M).liveRemainder n ω k = NestedSampling.liveRemainder M.toSamplerData n ω k := by
  rw [liveRemainder, gaussian_liveMean]
  rfl

theorem gaussian_total (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (gaussian M).total n ω k = NestedSampling.total M.toSamplerData n ω k := by
  rw [total, gaussian_deadSum, gaussian_liveRemainder]
  rfl

theorem gaussian_stopTime (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) :
    (gaussian M).stopTime n ω δ = NestedSampling.stopTime M.toSamplerData n ω δ := by
  classical
  let first (r a : ℕ → ℝ) : Option ℕ :=
    if h : ∃ k : ℕ, 1 ≤ k ∧ r k < δ * a k then some (Nat.find h) else none
  exact congrArg₂ first (funext (gaussian_liveRemainder M n ω)) (funext (gaussian_deadSum M n ω))

theorem gaussian_stopIndex (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) :
    (gaussian M).stopIndex n ω δ = NestedSampling.stopIndex M.toSamplerData n ω δ := by
  rw [stopIndex, gaussian_stopTime]
  rfl

end NestedSampling.RefreshSchedule
