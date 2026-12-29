module

public import ParticleHorizonTotalMoment
public import ParticleHorizonRangeRecord

/-! # A polynomial Lp rate over all completed event indices

Use the integer part of log N divided by twice the record exponent.
The discounted projection up to that horizon and the entire remaining
weight beyond it then have the same polynomial order. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- An explicit sufficient decay exponent for bounded signed totals. -/
def totalExponent (M : Model d) : ℝ := 1 / (2 * recordExponent M)

theorem totalExponent_pos (M : Model d) : 0 < totalExponent M :=
  div_pos one_pos (mul_pos two_pos (recordExponent_pos M))

private theorem total_balance (M : Model d) (n : ℕ) :
    ∃ k : ℕ, exp ((recordExponent M - 1)*k) / sqrt (population n) ≤
      population n ^ (-totalExponent M) ∧
      remainingWeight n (completed n k) ≤ exp 1 * population n ^ (-totalExponent M) := by
  let a := recordExponent M
  let c := totalExponent M
  let L := log (population n)
  let k := ⌊L*c⌋₊
  have ha : 0 < a := recordExponent_pos M
  have ha' : 0 ≤ a - 1 := by unfold a recordExponent; linarith [sourceExponent_pos M]
  have hL : 0 ≤ L := log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hk : (k:ℝ) ≤ L*c := Nat.floor_le (mul_nonneg hL (totalExponent_pos M).le)
  have hN : 0 < population n := by unfold population; positivity
  have hc : a * c = 1/2 := by
    change a * (1/(2*a)) = 1/2
    field_simp
  have he : population n ^ (-totalExponent M) = exp (-(L*c)) := by
    rw [rpow_def_of_pos hN,mul_neg]
  refine ⟨k,?_,?_⟩
  · rw [he,show sqrt (population n) = exp (L/2) by unfold L; rw [exp_half,exp_log hN],
      ← exp_sub,exp_le_exp]
    change (a-1)*k - L/2 ≤ -(L*c)
    linarith only [mul_le_mul_of_nonneg_left hk ha',congrArg (L * ·) hc]
  · have hgrid : completed n k = (n+2)*k := by
      rw [completed,show population n * k = (↑((n+2)*k : ℕ) : ℝ) by simp [population],
        Nat.floor_natCast]
    rw [he,hgrid,remainingWeight,← exp_add,exp_le_exp]
    push_cast
    rw [neg_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) + 2 ≠ 0)]
    unfold k
    linarith only [Nat.lt_floor_add_one (L*c)]

variable (S : RefreshSchedule M)

/-- The absolute error supremum over the infinite countable grid.
Each entry includes the exact completed live remainder. -/
def allTotalError (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ j : ℕ, |gridTotal S f n ω j - ∫ x, f x ∂M.prior|

theorem gridTotal_le_allTotalError {B : ℝ} {f : Point d → ℝ} (bf : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    |gridTotal S f n ω j - ∫ x, f x ∂M.prior| ≤ allTotalError S f n ω := by
  refine le_ciSup (f := fun i => |gridTotal S f n ω i - ∫ x, f x ∂M.prior|) ?_ j
  exact ⟨B + |∫ x, f x ∂M.prior|,forall_mem_range.mpr fun i =>
    (abs_sub ..).trans (add_le_add (abs_gridTotal S bf n ω i) le_rfl)⟩

private theorem allTotalError_le {B : ℝ} {f : Point d → ℝ} (bf : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) (H : ℝ) (hH : 0 ≤ H) :
    ‖allTotalError S f n ω‖ ≤
      2 * B * remainingWeight n (completed n H) +
      supError H (fun ω t => totalAt S t f n ω - ∫ x, f x ∂M.prior) ω := by
  have hN : 0 < population n := by unfold population; positivity
  let j := completed n H
  let z := ∫ x, f x ∂M.prior
  have hy (i : ℕ) (hi : i ≤ j) : |gridTotal S f n ω i - z| ≤
      supError H (fun ω t => totalAt S t f n ω - z) ω := by
    have ht : (i:ℝ) / population n ≤ H := (div_le_iff₀' hN).mpr
      ((Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg hN.le hH)))
    have hb : BddAbove (range fun t : ClockInterval H => |totalAt S t f n ω - z|) :=
      ⟨B + |z|,forall_mem_range.mpr fun t =>
        (abs_sub ..).trans (add_le_add (abs_gridTotal S bf n ω _) le_rfl)⟩
    apply le_trans _ (le_ciSup hb ⟨i / population n,by positivity,ht⟩)
    change _ ≤ |gridTotal S f n ω (completed n (i / population n)) - z|
    rw [completed_grid]
  have hn : 0 ≤ allTotalError S f n ω := Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.norm_of_nonneg hn]
  apply ciSup_le
  intro i
  rcases le_total i j with h | h
  · have hB := (abs_nonneg _).trans (bf 0)
    exact (hy i h).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (exp_nonneg _)))
  · exact (abs_sub_le _ (gridTotal S f n ω j) _).trans
      (add_le_add (gridTotal_tail S bf n ω h) (hy j le_rfl))

/-- The supremum is inside the row Lp norm. One constant works for
every population and deterministic bounded Borel test in the envelope. -/
theorem allTotal_rate (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      MemLp (allTotalError S f n) p (runLaw M.toSamplerData n) ∧
      lpNorm (allTotalError S f n) p (runLaw M.toSamplerData n) ≤
        C * population n ^ (-totalExponent M) := by
  obtain ⟨A,hA,ha⟩ := horizon_total S hrev p hp B
  refine ⟨2 * |B| * exp 1 + A,by positivity,?_⟩
  intro n f hf bf
  obtain ⟨k,hk,ht⟩ := total_balance M n
  have hB := (abs_nonneg _).trans (bf 0)
  let X := fun ω t => totalAt S t f n ω - ∫ x, f x ∂M.prior
  let μ := runLaw M.toSamplerData n
  let D := 2*B*remainingWeight n (completed n k)
  let Z := (fun _ : Noise M.toSamplerData n => D) + supError k X
  have hd : 0 ≤ D := mul_nonneg (by positivity) (exp_nonneg _)
  obtain ⟨hx,hX⟩ := unscale_horizon (M := M) (H := k) (n := n) (p := p)
    X (ha k n hf bf)
  have hz : MemLp Z p μ := (memLp_const _).add hx
  have hm : Measurable (allTotalError S f n) := Measurable.iSup fun j =>
    continuous_abs.measurable.comp ((measurable_gridTotal S hf n j).sub_const _)
  have hb (ω) : ‖allTotalError S f n ω‖ ≤ Z ω := allTotalError_le S bf n ω k (Nat.cast_nonneg _)
  refine ⟨hz.mono' hm.aestronglyMeasurable (ae_of_all _ hb), (lpNorm_mono_real hz hb).trans ?_⟩
  apply (lpNorm_add_le (f := fun _ => D) (g := supError k X)
    (memLp_const _) (by exact_mod_cast hp : (1:ENNReal) ≤ p)).trans
  rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_of_nonneg hd,abs_of_nonneg hB,add_mul,mul_assoc (2*B)]
  rw [mul_div_assoc] at hX
  exact add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
    (hX.trans (mul_le_mul_of_nonneg_left hk hA))

end ParticleReview.Shrinking
