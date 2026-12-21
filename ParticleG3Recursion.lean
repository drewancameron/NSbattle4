module

public import ParticleG3Path
import all ParticleFamilyRecursion

/-! # G3. Two stopped paths on the same family tree

At a shared event the two concentrated updates have exactly the same seed.
The product of the two diffuse decrements has a minus sign because the
cross terms are evaluated after the predictable decrements.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t u : ℝ} {U V : ℝ → Point d → ℝ} {D E X Y : G3Array M}

private def cross (U : ℝ → Point d → ℝ) (D W : G3Array M) (n j : ℕ)
    (ω : Noise M.toSamplerData n) :=
  W n j (family S n ω j (parentLabel S n j ω)) ω * g3Birth S U n j ω -
    ∑ a, W n j a ω * D n j a ω

private def pair (t : ℝ) (U : ℝ → Point d → ℝ) (D : G3Array M)
    (u : ℝ) (V : ℝ → Point d → ℝ) (E : G3Array M) (n j : ℕ) (ω : Noise M.toSamplerData n) :=
  ∑ a, g3Path S U D n (min j (completed n t)) a ω *
    g3Path S V E n (min j (completed n u)) a ω

private theorem advance (n j : ℕ) (ω : Noise M.toSamplerData n) (a : Label n) :
    let P k := g3Path S U D n (min k (completed n t)) a ω
    let W := g3Before S t U D n j a ω
    P (j+1) = W + familyIncrement S n j a ω *
        (if j < completed n t then g3Birth S U n j ω else 0) ∧
    P j = W + (if j < completed n t then D n j a ω else 0) := by
  intro P W
  by_cases hj : j < completed n t
  · simp only [P,W,g3Before,ite_eq_left hj,min_eq_left hj.le,
      min_eq_left (Nat.succ_le_of_lt hj),g3Path_succ]
    constructor <;> ring
  · have hl := le_of_not_gt hj
    simp [P,W,g3Before,hj,min_eq_right hl,min_eq_right (hl.trans j.le_succ)]

private theorem pair_step (n j : ℕ) (ω : Noise M.toSamplerData n) :
    pair S t U D u V E n (j+1) ω - pair S t U D u V E n j ω =
      (if j < completed n t then cross S U D (g3Before S u V E) n j ω else 0) +
      (if j < completed n u then cross S V E (g3Before S t U D) n j ω else 0) +
      (if j < min (completed n t) (completed n u) then
        g3Birth S U n j ω * g3Birth S V n j ω - ∑ a, D n j a ω * E n j a ω else 0) := by
  have ha (a) := advance (t := t) (U := U) (D := D) S n j ω a
  have hb (a) := advance (t := u) (U := V) (D := E) S n j ω a
  have he := update_sum (family S n ω j (parentLabel S n j ω))
    (fun a => g3Before S t U D n j a ω) (fun a => g3Before S u V E n j a ω)
    (fun a => if j < completed n t then D n j a ω else 0)
    (fun a => if j < completed n u then E n j a ω else 0)
    (if j < completed n t then g3Birth S U n j ω else 0)
    (if j < completed n u then g3Birth S V n j ω else 0)
  simp only [pair,fun a => (ha a).1,fun a => (hb a).1,fun a => (ha a).2,fun a => (hb a).2]
  apply he.trans
  by_cases ht : j < completed n t <;> by_cases hu : j < completed n u <;>
    simp [lt_min_iff,ht,hu,cross]

private theorem recursion (n : ℕ) (ω : Noise M.toSamplerData n) :
    let k := completed n t
    let l := completed n u
    (∑ a, g3Path S U D n k a ω * g3Path S V E n l a ω) -
    ((∑ a : Label n, g3Centered M U 0 (ω.1 a) * g3Centered M V 0 (ω.1 a)) +
      ∑ j ∈ Finset.range (completed n (min t u)), g3Birth S U n j ω * g3Birth S V n j ω) =
      (∑ j ∈ Finset.range k, cross S U D (g3Before S u V E) n j ω) +
      (∑ j ∈ Finset.range l, cross S V E (g3Before S t U D) n j ω) -
      (∑ j ∈ Finset.range (completed n (min t u)), ∑ a, D n j a ω * E n j a ω) := by
  intro k l
  have hm : Monotone (completed n) := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_left h (by unfold population; positivity))
  have he := Finset.sum_range_sub (fun j => pair S t U D u V E n j ω) (max k l)
  simp_rw [pair_step,Finset.sum_add_distrib] at he
  rw [sum_stopped _ _ (le_max_left k l),sum_stopped _ _ (le_max_right k l),
    sum_stopped _ _ ((min_le_left k l).trans (le_max_left k l)),Finset.sum_sub_distrib] at he
  have hf : pair S t U D u V E n 0 ω =
      ∑ a : Label n, g3Centered M U 0 (ω.1 a) * g3Centered M V 0 (ω.1 a) := by
    simp [pair,g3Path]
  have hg : pair S t U D u V E n (max k l) ω =
      ∑ a, g3Path S U D n k a ω * g3Path S V E n l a ω := by
    unfold pair
    rw [min_eq_right (le_max_left k l),min_eq_right (le_max_right k l)]
  rw [hf,hg] at he
  rw [hm.map_min]
  dsimp only [k,l] at *
  linarith only [he]

private theorem quadratic_small (h : G3Slot S t U D X) (g : G3Slot S u V E Y) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n (min t u)),
      ∑ a, D n j a ω * E n j a ω) / population n) := by
  obtain ⟨B,hB,hb⟩ := h.bound
  obtain ⟨C,hC,hc⟩ := g.bound
  have h0 := le_min h.time g.time
  apply (familySmall_mesh S h0 (min t u * (B*C))).mono
  intro n ω
  let N := population n
  let K := completed n (min t u)
  have hN : 0 < N := by unfold N population; positivity
  have hK : (K:ℝ) ≤ N*min t u := Nat.floor_le (mul_nonneg hN.le h0)
  have hm : Monotone (completed n) := fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hN.le)
  let R a := familyRecordCount S n K a ω
  have hq (j) (hj : j ∈ Finset.range K) :
      |∑ a, D n j a ω * E n j a ω| ≤ (B/N)*(C/N) * ∑ a, R a^2 := by
    have hj' := Finset.mem_range.mp hj
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)
    have hd := familyRecordCount_mono S n a ω hj'.le
    have hx := (hb n j (hj'.trans_le (hm (min_le_left ..))) a ω).trans
      (mul_le_mul_of_nonneg_left hd (by change 0 ≤ B/N; positivity))
    have hy := (hc n j (hj'.trans_le (hm (min_le_right ..))) a ω).trans
      (mul_le_mul_of_nonneg_left hd (by change 0 ≤ C/N; positivity))
    rw [abs_mul, sq, mul_mul_mul_comm]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [abs_div,abs_of_pos hN]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum hq)) hN.le).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hp := Finset.sum_nonneg (s := Finset.univ) fun a _ => sq_nonneg (R a)
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (by positivity : 0 ≤ (B/N)*(C/N) * ∑ a, R a^2)) hN.le).trans_eq
  change N * min t u * (B/N*(C/N) * ∑ a, R a^2) / N =
    min t u * (B*C) / N * ((∑ a, R a^2) / N)
  field_simp

theorem g3Path_product (h : G3Slot S t U D X) (g : G3Slot S u V E Y) :
    FamilySmall M (fun n ω =>
      (∑ a, g3Path S U D n (completed n t) a ω * g3Path S V E n (completed n u) a ω) /
        population n - g3Product S t U u V n ω) := by
  obtain ⟨B,hB,hb⟩ := h.before_bound
  obtain ⟨C,hC,hc⟩ := g.before_bound
  have ha := h.linear (g3Before S u V E) C hC (fun n j _ => g.before_meas n j) (fun n j _ => hc n j)
  have hz := g.linear (g3Before S t U D) B hB (fun n j _ => h.before_meas n j) (fun n j _ => hb n j)
  apply ((ha.add hz).sub (quadratic_small S h g)).congr
  intro n ω
  rw [← add_div,← sub_div,g3Product,← sub_div]
  exact congrArg (· / population n) (recursion S n ω).symm

end ParticleReview
