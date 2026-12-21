module

public import ParticleG4Error
public import ParticleG4Record

/-! # Transporting the cell estimate through the reset seed forest -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t B : ℝ} {U : ℝ → Point d → ℝ}

/-- The records can be enlarged to the terminal history after taking absolute
values. The inner sum is always over grid cells at a single fixed position. -/
theorem resetRecord_sum_bound (n b K : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (F : ℕ → Point d → ℝ) {A : ℝ}
    (h : ∀ x, (∑ j ∈ Finset.range K, |F j x|) ≤ A) :
    (∑ j ∈ Finset.range K, |resetRecord S n b j a ω (F j)|) ≤
      A * resetRecordCount S n b K a ω := by
  have hinc (j) : 0 ≤ (if b ≤ j then resetIncrement S n b j a ω else 0) ∧
      (if b ≤ j then resetIncrement S n b j a ω else 0) ≤ resetIncrement S n b j a ω := by
    split <;> simp [(resetIncrement_bounds S n b j a ω).1]
  let R := fun j y => |F j y|
  have he (j) (hj : j ∈ Finset.range K) :
      |resetRecord S n b j a ω (F j)| ≤ resetRecord S n b K a ω (R j) := by
    unfold resetRecord
    apply (abs_add_le ..).trans
    apply add_le_add le_rfl
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp only [abs_mul,abs_of_nonneg (hinc _).1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Finset.mem_range.mp hj).le)
      (fun k _ _ => mul_nonneg (hinc k).1 (abs_nonneg _))
  apply (Finset.sum_le_sum he).trans
  simp only [resetRecord, resetRecordCount, Finset.sum_add_distrib,mul_add,mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply add_le_add (h _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_comm A]
  exact mul_le_mul (hinc i).2 (h _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (resetIncrement_bounds S n b i a ω).1

theorem resetRecord_sub (n b j : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (f g : Point d → ℝ) :
    resetRecord S n b j a ω (fun x => f x - g x) =
      resetRecord S n b j a ω f - resetRecord S n b j a ω g := by
  simp only [resetRecord,mul_sub,Finset.sum_sub_distrib]
  ring

def resetDecrement (n b j : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (U : ℝ → Point d → ℝ) :=
  resetRecord S n b j a ω (U (familyGrid n j)) -
    resetRecord S n b j a ω (U (familyGrid n (j+1)))

theorem resetDecrement_bound (h : FamilyCurve S t U B) (n b j : ℕ)
    (hj : j < completed n t) (a : Label n) (ω : Noise M.toSamplerData n) :
    |resetDecrement S n b j a ω U| ≤ (B/population n) * resetRecordCount S n b j a ω := by
  rw [resetDecrement,← resetRecord_sub]
  apply resetRecord_bound
  intro x
  apply (h.lip _ (familyGrid_mem h.time hj.le) _ (familyGrid_mem h.time hj) x).trans_eq
  rw [abs_sub_comm,familyGrid_step,abs_of_nonneg (by unfold population; positivity),mul_one_div]

/-- This estimate does not require adaptedness of the weights. -/
theorem small_reset_weighted_cell (hrev : S.Reversible) (h : FamilyCurve S t U B)
    (b : ℕ → ℕ) (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * resetRecordCount S n (b n) k a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      ∑ a, W n j a ω * resetRecord S n (b n) j a ω
        (familyCellError S n j (S.currentMass n ω j) U)) / population n) := by
  let C := (2 ^ S.moves.length - 1) * (2*B) + B
  have hB := h.pos
  have ht := h.time
  have hC : 0 ≤ C := add_nonneg (mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)) hB
  apply ((resetSmall_envelope S hrev ht b (B*C*(2/r t))).add
    (resetSmall_mesh S ht b (B*(C+t*B)))).mono
  intro n ω
  let K := completed n t
  let N := population n
  let D a := resetRecordCount S n (b n) K a ω
  let η := familyRadius S t n ω
  let A := C * (2*η/r t + 1/N) + t*B/N
  let F j := familyCellError S n j (S.currentMass n ω j) U
  have hN : 0 < N := by unfold N population; positivity
  have hF (x) : (∑ j ∈ Finset.range K, |F j x|) ≤ A :=
    familyCellError_sum S h n (S.currentMass n ω) (familyRadius_mesh S ht n ω)
      (familyRadius_cut S ht n ω) x
  have hb (a : Label n) :
      |∑ j ∈ Finset.range K, W n j a ω * resetRecord S n (b n) j a ω (F j)| ≤
        (B*A) * D a^2 := by
    have hd : 0 ≤ D a := zero_le_one.trans (resetRecordCount_bounds ..).1
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j ∈ Finset.range K, B * D a * |resetRecord S n (b n) j a ω (F j)| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        have hj' := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_right ((bW n j hj' a ω).trans
          (mul_le_mul_of_nonneg_left (resetRecordCount_mono S n (b n) a ω hj'.le) hB)) (abs_nonneg _)
      _ ≤ B * D a * (A * D a) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (resetRecord_sum_bound S n (b n) K a ω F hF) (by positivity)
      _ = _ := by ring
  rw [Finset.sum_comm,abs_div,abs_of_pos hN]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun a _ => hb a)) hN.le).trans_eq
  rw [← Finset.mul_sum]
  change B*A * (∑ a, D a^2) / N =
    B*C*(2/r t)*η*((∑ a, D a^2)/N) + B*(C+t*B)/N*((∑ a, D a^2)/N)
  unfold A
  ring

end ParticleReview
