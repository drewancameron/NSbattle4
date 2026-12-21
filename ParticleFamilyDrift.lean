module

public import ParticleFamilyError

/-! # Transporting the cell estimate through the seed forest -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t B : ℝ} {U : ℝ → Point d → ℝ}

/-- The records can be enlarged to the terminal history after taking absolute
values. The inner sum is always over grid cells at a single fixed position. -/
theorem familyRecord_sum_bound (n K : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (F : ℕ → Point d → ℝ) {A : ℝ}
    (h : ∀ x, (∑ j ∈ Finset.range K, |F j x|) ≤ A) :
    (∑ j ∈ Finset.range K, |familyRecord S n j a ω (F j)|) ≤
      A * familyRecordCount S n K a ω := by
  let R := fun j y => |F j y|
  have he (j) (hj : j ∈ Finset.range K) :
      |familyRecord S n j a ω (F j)| ≤ familyRecord S n K a ω (R j) := by
    unfold familyRecord
    apply (abs_add_le ..).trans
    apply add_le_add le_rfl
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp only [abs_mul,abs_of_nonneg (familyIncrement_bounds S n _ a ω).1]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Finset.mem_range.mp hj).le)
      (fun k _ _ => mul_nonneg (familyIncrement_bounds S n k a ω).1 (abs_nonneg _))
  apply (Finset.sum_le_sum he).trans
  simp only [familyRecord, familyRecordCount, Finset.sum_add_distrib,mul_add,mul_one,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply add_le_add (h _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_comm A]
  exact mul_le_mul_of_nonneg_left (h _) (familyIncrement_bounds S n i a ω).1

theorem familyRecord_sub (n j : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (f g : Point d → ℝ) :
    familyRecord S n j a ω (fun x => f x - g x) =
      familyRecord S n j a ω f - familyRecord S n j a ω g := by
  simp only [familyRecord,mul_sub,Finset.sum_sub_distrib]
  ring

def familyDecrement (n j : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (U : ℝ → Point d → ℝ) :=
  familyRecord S n j a ω (U (familyGrid n j)) -
    familyRecord S n j a ω (U (familyGrid n (j+1)))

theorem familyDecrement_bound (h : FamilyCurve S t U B) (n j : ℕ)
    (hj : j < completed n t) (a : Label n) (ω : Noise M.toSamplerData n) :
    |familyDecrement S n j a ω U| ≤ (B/population n) * familyRecordCount S n j a ω := by
  rw [familyDecrement,← familyRecord_sub]
  apply familyRecord_bound
  intro x
  apply (h.lip _ (familyGrid_mem h.time hj.le) _ (familyGrid_mem h.time hj) x).trans_eq
  rw [abs_sub_comm,familyGrid_step,abs_of_nonneg (by unfold population; positivity),mul_one_div]

/-- This estimate does not require adaptedness of the weights. -/
theorem small_weighted_cell (hrev : S.Reversible) (h : FamilyCurve S t U B)
    (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * familyRecordCount S n k a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      ∑ a, W n j a ω * familyRecord S n j a ω
        (familyCellError S n j (S.currentMass n ω j) U)) / population n) := by
  let C := (2 ^ S.moves.length - 1) * (2*B) + B
  have hB := h.pos
  have ht := h.time
  have hC : 0 ≤ C := add_nonneg (mul_nonneg
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)) hB
  apply ((familySmall_envelope S hrev ht (B*C*(2/r t))).add
    (familySmall_mesh S ht (B*(C+t*B)))).mono
  intro n ω
  let K := completed n t
  let N := population n
  let D a := familyRecordCount S n K a ω
  let η := familyRadius S t n ω
  let A := C * (2*η/r t + 1/N) + t*B/N
  let F j := familyCellError S n j (S.currentMass n ω j) U
  have hN : 0 < N := by unfold N population; positivity
  have hF (x) : (∑ j ∈ Finset.range K, |F j x|) ≤ A :=
    familyCellError_sum S h n (S.currentMass n ω) (familyRadius_mesh S ht n ω)
      (familyRadius_cut S ht n ω) x
  have hb (a : Label n) :
      |∑ j ∈ Finset.range K, W n j a ω * familyRecord S n j a ω (F j)| ≤
        (B*A) * D a^2 := by
    have hd : 0 ≤ D a := zero_le_one.trans (familyRecordCount_bounds ..).1
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j ∈ Finset.range K, B * D a * |familyRecord S n j a ω (F j)| := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        have hj' := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_right ((bW n j hj' a ω).trans
          (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hj'.le) hB)) (abs_nonneg _)
      _ ≤ B * D a * (A * D a) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (familyRecord_sum_bound S n K a ω F hF) (by positivity)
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
