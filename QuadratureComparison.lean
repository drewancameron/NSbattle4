module

public import EvidenceCentre

/-! # Uniform comparison of exact and G5 quadrature on the same run -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- The G5 width factor is at least one. Its relative error on the exact-width
sum is at most one mesh width, including the smallest supported population. -/
theorem widthFactor_relative_bounds (n : ℕ) :
    1 ≤ widthFactor n ∧ 1 - (widthFactor n)⁻¹ ≤ 1 / population n := by
  let N := population n
  let x := 1 / N
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := (div_le_one hN).mpr (by dsimp [N, population]; linarith)
  have hNx : N * x = 1 := by dsimp [x]; field_simp
  have hf : widthFactor n = N * (Real.exp x - 1) := rfl
  have h1 : 1 ≤ widthFactor n := by
    rw [hf, ← hNx]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) hN.le
  have he : (1-x) * Real.exp x ≤ 1 := by
    simpa [Real.exp_neg, (Real.exp_pos x).ne'] using
      mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg x) (Real.exp_pos x).le
  have hfexp : widthFactor n ≤ Real.exp x := by
    rw [hf]
    calc
      _ ≤ N * (x * Real.exp x) := mul_le_mul_of_nonneg_left (by linarith) hN.le
      _ = _ := by rw [← mul_assoc, hNx, one_mul]
  have h : (1-x) * widthFactor n ≤ 1 :=
    (mul_le_mul_of_nonneg_left hfexp (sub_nonneg.mpr hx1)).trans he
  refine ⟨h1, ?_⟩
  have hfpos := zero_lt_one.trans_le h1
  change 1 - (widthFactor n)⁻¹ ≤ x
  have hr : 1 - x ≤ (widthFactor n)⁻¹ := by
    rw [← one_div, le_div_iff₀ hfpos]
    exact h
  linarith

/-- For N = n+2 the factor itself lies in [1, 1+2/N]. -/
theorem widthFactor_sub_one_bounds (n : ℕ) :
    0 ≤ widthFactor n - 1 ∧ widthFactor n - 1 ≤ 2 / population n := by
  obtain ⟨h1, he⟩ := widthFactor_relative_bounds n
  have hN : 2 ≤ population n := by simp [population]
  have hNpos : 0 < population n := by linarith
  have hfpos := zero_lt_one.trans_le h1
  have hr : 1 - 1 / population n ≤ 1 / widthFactor n := by
    rw [one_div (widthFactor n)]
    linarith
  have h := (le_div_iff₀ hfpos).mp hr
  field_simp [hNpos.ne'] at h
  refine ⟨sub_nonneg.mpr h1, (le_div_iff₀ hNpos).mpr ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hN)]

theorem deadSum_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 ≤ deadSum M.toSamplerData n ω k ∧ deadSum M.toSamplerData n ω k ≤ 1 - remainingWeight n k := by
  unfold deadSum
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos n i).le (M.likelihood_pos _).le, ?_⟩
  rw [← sum_eventWeight n k]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (eventWeight_succ_pos n i).le (M.likelihood_le_one _)

/-- At every completed event the exact dead sum lies above the G5 sum by at most 1/N. -/
theorem deadSum_sub_g5_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    deadSum M.toSamplerData n ω k - g5DeadSum M.toSamplerData n ω k ∈ Icc 0 (1 / population n) := by
  obtain ⟨hn, hb⟩ := deadSum_bounds M n ω k
  obtain ⟨hf, herr⟩ := widthFactor_relative_bounds n
  have hrel : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  have hS : deadSum M.toSamplerData n ω k ≤ 1 := hb.trans (sub_le_self _ (Real.exp_pos _).le)
  have hid : g5DeadSum M.toSamplerData n ω k = (widthFactor n)⁻¹ * deadSum M.toSamplerData n ω k := by
    rw [deadSum_eq_g5, ← mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans_le hf).ne', one_mul]
  rw [hid, ← one_sub_mul]
  exact ⟨mul_nonneg hrel hn, (mul_le_of_le_one_right hrel hS).trans herr⟩

/-- The live remainders coincide, so the total difference has the same bound. -/
theorem total_sub_g5_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    total M.toSamplerData n ω k -
      (g5DeadSum M.toSamplerData n ω k + liveRemainder M.toSamplerData n ω k) ∈ Icc 0 (1 / population n) := by
  simpa only [total, add_sub_add_right_eq_sub] using deadSum_sub_g5_bounds M n ω k

private theorem scaled_quadrature_bounds {e : ℝ} {n : ℕ} (he : e ∈ Icc 0 (1 / population n)) :
    Real.sqrt (population n) * e ∈ Icc 0 (1 / Real.sqrt (population n)) := by
  have hN : 0 < population n := by unfold population; positivity
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) he.1, ?_⟩
  calc
    _ ≤ Real.sqrt (population n) * (1 / population n) := by gcongr; exact he.2
    _ = _ := by field_simp; exact Real.sq_sqrt hN.le

theorem scaled_deadSum_sub_g5_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    Real.sqrt (population n) * (deadSum M.toSamplerData n ω k - g5DeadSum M.toSamplerData n ω k) ∈
      Icc 0 (1 / Real.sqrt (population n)) := scaled_quadrature_bounds (deadSum_sub_g5_bounds M n ω k)

theorem scaled_total_sub_g5_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    Real.sqrt (population n) * (total M.toSamplerData n ω k -
      (g5DeadSum M.toSamplerData n ω k + liveRemainder M.toSamplerData n ω k)) ∈
      Icc 0 (1 / Real.sqrt (population n)) := scaled_quadrature_bounds (total_sub_g5_bounds M n ω k)

/-- A bound on the difference at every observation time passes to the actual polygon,
including its shortened last cell and the singleton horizon. -/
theorem polygon_sub_bounds {ι : Type*} {N : ℕ} (hN : 0 < N) {H t C : ℝ} (ht : t ∈ Icc 0 H)
    {u v : ℝ → ι → ℝ} (i : ι) (h : ∀ s ∈ Icc 0 H, u s i - v s i ∈ Icc 0 C) :
    polygon H N u t i - polygon H N v t i ∈ Icc 0 C := by
  by_cases hlast : H = 0 ∨ t = H
  · simp only [polygon, ite_eq_left hlast]
    exact h t ht
  have hNH : 0 < (N : ℝ) := by exact_mod_cast hN
  let k := ⌊(N : ℝ) * t⌋₊
  let a : ℝ := k / (N : ℝ)
  let b : ℝ := min H (((k : ℝ) + 1) / (N : ℝ))
  have hat : a ≤ t := (div_le_iff₀ hNH).mpr (by
    simpa [k, mul_comm] using Nat.floor_le (mul_nonneg hNH.le ht.1))
  have htb : t < b := lt_min (lt_of_le_of_ne ht.2 (fun h => hlast (Or.inr h)))
    ((lt_div_iff₀ hNH).mpr (by simpa [k, mul_comm] using Nat.lt_floor_add_one ((N : ℝ) * t)))
  let θ := (t-a) / (b-a)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr (hat.trans htb.le))
  have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr (hat.trans_lt htb))).mpr (by linarith)
  have ha := h a ⟨div_nonneg (Nat.cast_nonneg _) hNH.le, hat.trans ht.2⟩
  have hb := h b ⟨ht.1.trans htb.le, min_le_left _ _⟩
  simp only [polygon, ite_eq_right hlast]
  change (1-θ) * u a i + θ * u b i - ((1-θ) * v a i + θ * v b i) ∈ _
  rw [show (1-θ) * u a i + θ * u b i - ((1-θ) * v a i + θ * v b i) =
      (1-θ) * (u a i - v a i) + θ * (u b i - v b i) by ring]
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) ha.1) (mul_nonneg hθ0 hb.1),
    calc
      _ ≤ (1-θ) * C + θ * C := add_le_add (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hb.2 hθ0)
      _ = C := by ring⟩

/-- Both completed totals use the post-replacement live mean and the same evidence centre.
The challenge polygon preserves the deterministic scaled comparison. -/
theorem polygon_evidence_sub_g5_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    polygon H (n+2) (fun s (_ : Unit) => Real.sqrt (population n) *
      (total M.toSamplerData n ω (completed n s) - M.evidence)) t () -
    polygon H (n+2) (fun s (_ : Unit) => Real.sqrt (population n) *
      ((g5DeadSum M.toSamplerData n ω (completed n s) +
        liveRemainder M.toSamplerData n ω (completed n s)) - M.evidence)) t () ∈
      Icc 0 (1 / Real.sqrt (population n)) := by
  apply polygon_sub_bounds (by omega) ht ()
  intro s _
  simpa only [← mul_sub, sub_sub_sub_cancel_right] using scaled_total_sub_g5_bounds M n ω (completed n s)

/-- The common bound for both completed estimates and their interpolants vanishes at CLT scale. -/
theorem tendsto_quadrature_error_bound :
    Tendsto (fun n => 1 / Real.sqrt (population n)) atTop (𝓝 0) := by
  apply Filter.Tendsto.const_div_atTop
  apply Real.tendsto_sqrt_atTop.comp
  exact tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop

end NestedSampling
