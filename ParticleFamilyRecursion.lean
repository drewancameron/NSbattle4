module

public import ParticleFamilyScore

/-! # G1, step 3. Two terminal times in the same seed forest

Each slot advances to its next grid time and then adds the newborn. Both
cross terms use right endpoints. Their time decrements leave one second-order
term, with a minus sign, only during the overlap of the two histories.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def familyPair (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ)
    (t : ℝ) (U : ℝ → Point d → ℝ) (u : ℝ) (V : ℝ → Point d → ℝ) :=
  let k := min j (completed n t)
  let l := min j (completed n u)
  ∑ a, familyRecord S n k a ω (U (familyGrid n k)) *
    familyRecord S n l a ω (V (familyGrid n l))

def familyQuadratic (n j : ℕ) (ω : Noise M.toSamplerData n) (U V : ℝ → Point d → ℝ) :=
  ∑ a, familyDecrement S n j a ω U * familyDecrement S n j a ω V

private theorem update_sum {n : ℕ} (p : Label n) (X Y D E : Label n → ℝ) (b c : ℝ) :
    (∑ a, (X a + (if p = a then (1:ℝ) else 0)*b) *
      (Y a + (if p = a then (1:ℝ) else 0)*c)) -
    (∑ a, (X a + D a) * (Y a + E a)) =
    (Y p*b - ∑ a, Y a*D a) + (X p*c - ∑ a, X a*E a) +
      (b*c - ∑ a, D a*E a) := by
  have h (a : Label n) :
      (X a + (if p = a then (1:ℝ) else 0)*b)*(Y a + (if p = a then (1:ℝ) else 0)*c) -
      (X a+D a)*(Y a+E a) =
      (if p = a then Y a*b + X a*c + b*c else 0) - (Y a*D a + X a*E a + D a*E a) := by
    split <;> ring
  rw [← Finset.sum_sub_distrib]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true]
  ring

private theorem slot_eq (n j : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (U : ℝ → Point d → ℝ) (a : Label n) :
    let X k := familyRecord S n (min k (completed n t)) a ω (U (familyGrid n (min k (completed n t))))
    let W := familyBefore S t U n j a ω
    X (j+1) = W + familyIncrement S n j a ω *
        (if j < completed n t then U (familyGrid n (j+1)) (S.birth n ω (j+1)) else 0) ∧
    X j = W + (if j < completed n t then familyDecrement S n j a ω U else 0) := by
  intro X W
  by_cases hj : j < completed n t
  · simp only [X,W,familyBefore,ite_eq_left hj,min_eq_left hj.le,
      min_eq_left (Nat.succ_le_of_lt hj),familyRecord_succ,familyDecrement]
    exact ⟨trivial,by ring⟩
  · have hl := le_of_not_gt hj
    simp [X,W,familyBefore,hj,min_eq_right hl,min_eq_right (hl.trans j.le_succ)]

theorem familyPair_step (n j : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (U : ℝ → Point d → ℝ) (u : ℝ) (V : ℝ → Point d → ℝ) :
    familyPair S n ω (j+1) t U u V - familyPair S n ω j t U u V =
      (if j < completed n t then familyScore S n j ω U u V else 0) +
      (if j < completed n u then familyScore S n j ω V t U else 0) +
      (if j < min (completed n t) (completed n u) then
        U (familyGrid n (j+1)) (S.birth n ω (j+1)) *
        V (familyGrid n (j+1)) (S.birth n ω (j+1)) - familyQuadratic S n j ω U V else 0) := by
  let p := family S n ω j (parentLabel S n j ω)
  let X a := familyBefore S t U n j a ω
  let Y a := familyBefore S u V n j a ω
  let D a := if j < completed n t then familyDecrement S n j a ω U else 0
  let E a := if j < completed n u then familyDecrement S n j a ω V else 0
  let b := if j < completed n t then U (familyGrid n (j+1)) (S.birth n ω (j+1)) else 0
  let c := if j < completed n u then V (familyGrid n (j+1)) (S.birth n ω (j+1)) else 0
  have he := update_sum p X Y D E b c
  have hx (a) := (slot_eq S n j ω t U a).1
  have hy (a) := (slot_eq S n j ω u V a).1
  have hx' (a) := (slot_eq S n j ω t U a).2
  have hy' (a) := (slot_eq S n j ω u V a).2
  simp only [familyPair,hx,hy,hx',hy']
  apply he.trans
  by_cases ht : j < completed n t <;> by_cases hu : j < completed n u <;>
    simp [lt_min_iff, ht,hu,b,c,D,E,X,Y,p,familyScore,familyQuadratic]

private theorem sum_stopped (N k : ℕ) (h : k ≤ N) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, if j < k then f j else 0) = ∑ j ∈ Finset.range k, f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
  exact fun hj => hj.trans_le h

theorem familyPair_recursion (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (U : ℝ → Point d → ℝ) (u : ℝ) (V : ℝ → Point d → ℝ) :
    let k := completed n t
    let l := completed n u
    (∑ a, familyRecord S n k a ω (U (familyGrid n k)) *
      familyRecord S n l a ω (V (familyGrid n l))) -
    ((∑ a : Label n, U 0 (ω.1 a) * V 0 (ω.1 a)) +
      ∑ j ∈ Finset.range (completed n (min t u)),
        U (familyGrid n (j+1)) (S.birth n ω (j+1)) * V (familyGrid n (j+1)) (S.birth n ω (j+1))) =
      (∑ j ∈ Finset.range k, familyScore S n j ω U u V) +
      (∑ j ∈ Finset.range l, familyScore S n j ω V t U) -
      (∑ j ∈ Finset.range (completed n (min t u)), familyQuadratic S n j ω U V) := by
  intro k l
  have hm : Monotone (completed n) := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (by unfold population; positivity))
  let Z j := familyPair S n ω j t U u V
  have he := Finset.sum_range_sub Z (max k l)
  dsimp only [Z] at he
  simp_rw [familyPair_step, Finset.sum_add_distrib] at he
  rw [sum_stopped _ _ (le_max_left k l),sum_stopped _ _ (le_max_right k l),
    sum_stopped _ _ ((min_le_left k l).trans (le_max_left k l)),Finset.sum_sub_distrib] at he
  have hf : familyPair S n ω 0 t U u V = ∑ a : Label n, U 0 (ω.1 a) * V 0 (ω.1 a) := by
    simp [familyPair,familyGrid,familyRecord_zero]
  have hg : familyPair S n ω (max k l) t U u V =
      ∑ a, familyRecord S n k a ω (U (familyGrid n k)) *
        familyRecord S n l a ω (V (familyGrid n l)) := by
    unfold familyPair
    rw [min_eq_right (le_max_left k l),min_eq_right (le_max_right k l)]
  rw [hf,hg] at he
  rw [hm.map_min]
  dsimp only [k,l] at *
  linarith only [he]


/-- The product of the two time decrements is quadratically small on
each common cell. No martingale estimate is needed for this remainder. -/
theorem familyQuadratic_small {t u B : ℝ} {U V : ℝ → Point d → ℝ}
    (h : FamilyCurve S t U B) (g : FamilyCurve S u V B) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n (min t u)),
      familyQuadratic S n j ω U V) / population n) := by
  have h0 := le_min h.time g.time
  apply (familySmall_mesh S h0 (min t u * B^2)).mono
  intro n ω
  let N := population n
  let K := completed n (min t u)
  have hN : 0 < N := by unfold N population; positivity
  have hK : (K:ℝ) ≤ N*min t u := Nat.floor_le (mul_nonneg hN.le h0)
  have hm : Monotone (completed n) := fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hN.le)
  let D a := familyRecordCount S n K a ω
  have hB := h.pos
  have hb (j) (hj : j ∈ Finset.range K) :
      |familyQuadratic S n j ω U V| ≤ (B/N)^2 * ∑ a, D a^2 := by
    have hj' := Finset.mem_range.mp hj
    rw [familyQuadratic,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)
    have hd := familyRecordCount_mono S n a ω hj'.le
    have hx := (familyDecrement_bound S h n j (hj'.trans_le (hm (min_le_left ..))) a ω).trans
      (mul_le_mul_of_nonneg_left hd (by change 0 ≤ B/N; positivity))
    have hy := (familyDecrement_bound S g n j (hj'.trans_le (hm (min_le_right ..))) a ω).trans
      (mul_le_mul_of_nonneg_left hd (by change 0 ≤ B/N; positivity))
    rw [abs_mul,← mul_pow,sq]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [abs_div,abs_of_pos hN]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum hb)) hN.le).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hp := Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (D a)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (by positivity : 0 ≤ (B/N)^2 * ∑ a, D a^2)) hN.le).trans_eq
  change N * min t u * ((B/N)^2 * ∑ a, D a^2) / N =
    min t u * B^2 / N * ((∑ a, D a^2) / N)
  field_simp

end ParticleReview
