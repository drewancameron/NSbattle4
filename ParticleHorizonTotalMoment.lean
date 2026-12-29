module

public import ParticleHorizonTotalStep

/-! # Discounting saves one unit in the horizon exponent for totals

The source and live errors can grow with the horizon. Summing their
discounted bounds in Lp uses a geometric series, with a constant
independent of the number of unit intervals. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem discounted_moment (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (B : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n j : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      MemLp (discountedError S n f j) p (runLaw M.toSamplerData n) ∧
      lpNorm (discountedError S n f j) p (runLaw M.toSamplerData n) ≤
        A * exp ((recordExponent M - 1) * j) := by
  obtain ⟨D,hD,hd⟩ := horizon_record S hrev p hp
  obtain ⟨K,hK,hk⟩ := horizon_live S hrev p hp
  let a := recordExponent M
  refine ⟨(D+K) * max 1 B * exp a,by positivity,?_⟩
  intro n j f hf bf
  have b x := (bf x).trans (le_max_right (1:ℝ) B)
  have hH : 0 ≤ (j:ℝ)+1 := by positivity
  obtain ⟨hx,hX⟩ := hd hH n hf b
  obtain ⟨hv,hV⟩ := hk hH n hf bf
  refine ⟨(hx.add hv).const_smul _,?_⟩
  unfold discountedError
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left
    ((lpNorm_add_le hx (by exact_mod_cast hp : (1:ENNReal) ≤ p)).trans (add_le_add hX hV))
    (exp_nonneg _)).trans_eq
  unfold a
  rw [show (recordExponent M-1)*j = -(j:ℝ)+recordExponent M*j by ring,
    mul_add (recordExponent M) (j:ℝ) 1, mul_one, exp_add, exp_add]
  ring

private theorem discounted_sum {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), exp (b * j) ≤ 2 * exp (b * k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_add_one, mul_add, mul_one, exp_add]
    rw [two_mul (exp _ * exp _)]
    refine add_le_add (ih.trans ?_) le_rfl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp b]) (exp_nonneg _)

/-- Root-population moment of the completed total with the time
supremum inside the norm, up to any nonnegative integer horizon. -/
theorem horizon_total (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (B : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k n : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      let Y := supError k (fun ω t => totalFluctuation S n ω t f)
      MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤
        A * exp ((recordExponent M - 1) * k) := by
  obtain ⟨C,hC,hc⟩ := discounted_moment S hrev p hp B
  refine ⟨3*|B| + 4*C,by positivity,?_⟩
  intro k n f hf bf Y
  let b := recordExponent M - 1
  have hb : 1 ≤ b := by unfold b recordExponent; linarith [sourceExponent_pos M]
  let μ := runLaw M.toSamplerData n
  let U := ∑ j ∈ Finset.range (k+1), discountedError S n f j
  have hu : MemLp U p μ := memLp_finsetSum' _ fun j _ => (hc n j hf bf).1
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  have hU : lpNorm U p μ ≤ C * (2 * exp (b * k)) := by
    refine (lpNorm_sum_le (f := discountedError S n f) (fun j _ => (hc n j hf bf).1)
      hp').trans ?_
    apply le_trans (Finset.sum_le_sum fun j _ => (hc n j hf bf).2)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (discounted_sum hb k) hC
  let Z := (fun _ : Noise M.toSamplerData n => 3*B) + (2:ℝ) • U
  have hz : MemLp Z p μ := (memLp_const _).add (hu.const_smul _)
  have hd (ω) : ‖Y ω‖ ≤ Z ω := by
    have hY : 0 ≤ Y ω := Real.iSup_nonneg fun _ : ClockInterval k => abs_nonneg _
    rw [Real.norm_of_nonneg hY]
    let : Nonempty (ClockInterval k) := ⟨⟨0,le_rfl,Nat.cast_nonneg _⟩⟩
    apply ciSup_le
    intro t
    simp only [Z,Pi.add_apply,Pi.smul_apply,smul_eq_mul,U,Finset.sum_apply]
    exact total_projection_sum S n ω hf bf k t.2
  obtain ⟨_,hm⟩ := total_sup_moments S hrev (Nat.cast_nonneg k) hf bf p hp
  refine ⟨(hm n).1,(lpNorm_mono_real hz hd).trans ?_⟩
  apply (lpNorm_add_le (f := fun _ => 3*B) (g := (2:ℝ) • U) (memLp_const _) hp').trans
  rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),lpNorm_const_smul,
    coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have he : 1 ≤ exp (b*k) := one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans hb)
    (Nat.cast_nonneg k))
  apply (add_le_add (le_mul_of_one_le_right (by positivity : 0 ≤ 3*|B|) he)
    (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  unfold b
  ring

end ParticleReview.Shrinking
