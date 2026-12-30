module

public import ParticleSectionMaxRecord

/-! # Strict historical masks and surviving ties

Before event k+1, every earlier victim must have rank at least the current
maximum. The strict mask then removes every prior death and the current
victim. Add back exactly the tied surviving labels for any fresh order.
-/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} {n k : ℕ}

/-- Every earlier victim is at or above the current maximum. -/
def PastOrdered (z : X → ℝ) (t : Slice.Past X n k) : Prop :=
  ∀ (o : OrderCode n) (i : Fin k), cut z t.2 o ≤ cut z (t.1 i).1 (t.1 i).2.1

theorem pastOrdered_of_antitone (z : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (k : ℕ)
    (h : Antitone (fun i => cut z (directHistory z F n ζ i).1
      (directHistory z F n ζ i).2.1)) :
    PastOrdered z (Slice.past z F k ζ) := by
  intro o i
  exact (Slice.le_cut z (directHistory z F n ζ k).1 (directHistory z F n ζ k).2.1
    (victimRank z (directHistory z F n ζ k).1 o)).trans (h i.isLt.le)

variable {z f : X → ℝ} {t : Slice.Past X n k} {B : ℝ}

theorem PastOrdered.survivor_eq (ho : PastOrdered z t) (o : OrderCode n) (f : X → ℝ) :
    (∑ i, f (t.2 ((victimRank z t.2 o).succAbove i))) =
      recordSum z (fun x => if z x < cut z t.2 o then f x else 0) t +
      ∑ i, if z (t.2 ((victimRank z t.2 o).succAbove i)) = cut z t.2 o
        then f (t.2 ((victimRank z t.2 o).succAbove i)) else 0 := by
  let v := victimRank z t.2 o
  let g := fun x => if z x < cut z t.2 o then f x else 0
  have hd : (∑ i, g ((t.1 i).1 (victimRank z (t.1 i).1 (t.1 i).2.1))) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt_of_ge (ho o i))
  have hv : g (t.2 v) = 0 := ite_eq_right (lt_irrefl (cut z t.2 o))
  unfold recordSum
  rw [hd, add_zero, Fin.sum_univ_succAbove (fun i => g (t.2 i)) v, hv, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (Slice.le_cut z t.2 o (v.succAbove i)).lt_or_eq with hl | he
  · simp [g, v, show z (t.2 ((victimRank z t.2 o).succAbove i)) < cut z t.2 o from hl,
      show z (t.2 ((victimRank z t.2 o).succAbove i)) ≠ cut z t.2 o from hl.ne]
  · simp [g, v, show z (t.2 ((victimRank z t.2 o).succAbove i)) = cut z t.2 o from he]

theorem PastOrdered.survivor_error (ho : PastOrdered z t) (o : OrderCode n)
    (hb : ∀ x, |f x| ≤ B) :
    |(∑ i, f (t.2 ((victimRank z t.2 o).succAbove i))) -
      recordSum z (fun x => if z x < cut z t.2 o then f x else 0) t| ≤
      B * recordSum z ({x | z x = cut z t.2 o}.indicator 1) t := by
  let v := victimRank z t.2 o
  let g : X → ℝ := {x | z x = cut z t.2 o}.indicator 1
  have hn (x) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hB := (abs_nonneg _).trans (hb (t.2 v))
  rw [ho.survivor_eq o f, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (show (∑ i, g (t.2 (v.succAbove i))) ≤ recordSum z g t from ?_) hB))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [g, v, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split
    · simpa using hb (t.2 ((victimRank z t.2 o).succAbove i))
    · simp
  · unfold recordSum
    rw [Fin.sum_univ_succAbove (fun i => g (t.2 i)) v]
    exact (le_add_of_nonneg_left (hn _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hn _))

theorem PastOrdered.count_error (ho : PastOrdered z t) (o : OrderCode n) :
    |recordSum z (fun x => if z x < cut z t.2 o then (1:ℝ) else 0) t - population n| ≤
      1 + recordSum z ({x | z x = cut z t.2 o}.indicator 1) t := by
  have h := ho.survivor_error o (f := fun _ => 1) (B := 1) (by simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_one, one_mul] at h
  rw [abs_le] at h ⊢
  unfold population
  constructor <;> linarith

end ParticleReview.Growing
