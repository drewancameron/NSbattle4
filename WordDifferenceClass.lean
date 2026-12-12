module

public import WordOrbit
public import WordTelescoping

/-! # Close mixed words with a common inflow prefix (G4.29) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d m k j : ℕ} {δ : ℝ}

/-- Each letter has one kind and two strictly close parameters. The prefix is shared. -/
structure WordDifferenceIndex (m k j : ℕ) (δ : ℝ) where
  leaf : Fin m
  «prefix» : List (Icc (0:ℝ) 1)
  body : List (Bool × Icc (0:ℝ) 1 × Icc (0:ℝ) 1)
  hp : «prefix».length ≤ j
  hk : body.length ≤ k
  close : ∀ q ∈ body, |q.2.1.val - q.2.2.val| < δ

instance [NeZero m] : Nonempty (WordDifferenceIndex m k j δ) :=
  ⟨0, [], [], Nat.zero_le _, Nat.zero_le _, by simp⟩

def WordDifferenceIndex.leftWord (z : WordDifferenceIndex m k j δ) :=
  z.prefix.map (wordLetter true) ++ z.body.map (fun q => wordLetter q.1 q.2.1)

def WordDifferenceIndex.rightWord (z : WordDifferenceIndex m k j δ) :=
  z.prefix.map (wordLetter true) ++ z.body.map (fun q => wordLetter q.1 q.2.2)

def wordDifferenceTest (M : Model d) (F : Fin m → Point d → ℝ) (z : WordDifferenceIndex m k j δ) :=
  fun x => wordTest M (F z.leaf) z.leftWord x - wordTest M (F z.leaf) z.rightWord x

def wordDifferenceRadius (M : Model d) (k : ℕ) (δ : ℝ) : ℝ :=
  min 1 (sqrt ((2^(M.T+1)-1)*(k:ℝ)*δ))

theorem wordDifferenceTest_properties (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (z : WordDifferenceIndex m k j δ) :
    Measurable (wordDifferenceTest M F z) ∧ ∀ x, |wordDifferenceTest M F z x| ≤ 2 := by
  obtain ⟨ha,h⟩ := wordTest_measurable_bound M (hF z.leaf) (hb _) z.leftWord
  obtain ⟨hb',h'⟩ := wordTest_measurable_bound M (hF z.leaf) (hb _) z.rightWord
  exact ⟨ha.sub hb', fun x => (abs_sub ..).trans (by linarith [h x,h' x])⟩


def WordDifferenceIndex.prepend (z : WordDifferenceIndex m k j δ) (a : Icc (0:ℝ) 1) :
    WordDifferenceIndex m k (j+1) δ :=
  ⟨z.leaf, a :: z.prefix, z.body, Nat.succ_le_succ z.hp, z.hk, z.close⟩

theorem wordDifferenceTest_prepend (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (z : WordDifferenceIndex m k j δ)
    (a : Icc (0:ℝ) 1) : wordDifferenceTest M F (z.prepend a) =
      wordTest M (wordDifferenceTest M F z) [.inflow a] := by
  obtain ⟨ha,h⟩ := wordTest_measurable_bound M (hF z.leaf) (hb _) z.leftWord
  obtain ⟨hb',h'⟩ := wordTest_measurable_bound M (hF z.leaf) (hb _) z.rightWord
  exact (wordOp_sub M (.inflow a) ha hb' h h').symm

private theorem close_sum {α : Type*} (w : List α) (f : α → ℝ) (h : ∀ x ∈ w, f x < δ) :
    (w.map f).sum ≤ w.length * δ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add_one]
    linarith [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Shared prefix letters have zero displacement in the G4.13 telescope. -/
theorem integral_abs_wordDifferenceTest_le (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (hδ : 0 ≤ δ) (z : WordDifferenceIndex m k j δ) :
    (∫ x, |wordDifferenceTest M F z x| ∂M.prior) ≤ 2*(wordDifferenceRadius M k δ)^2 := by
  let w := z.prefix.map (fun a => (true,a,a)) ++ z.body
  have ht := integral_abs_wordTest_param_sub_le M w Prod.fst Prod.snd (hF z.leaf) (hb _)
  simp only [w, List.map_append, List.map_map, Function.comp_def, sub_self, abs_zero,
    List.sum_append, one_mul] at ht
  have hz : (z.prefix.map (fun _ => (0:ℝ))).sum = 0 := by simp
  rw [hz, zero_add] at ht
  have hκ : 0 ≤ (2:ℝ)^(M.T+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hs := close_sum z.body (fun q => |q.2.1.val-q.2.2.val|) z.close
  have hk : (z.body.length:ℝ) ≤ k := by exact_mod_cast z.hk
  have hr : (∫ x, |wordDifferenceTest M F z x| ∂M.prior) ≤ (2^(M.T+1)-1)*(k:ℝ)*δ := by
    rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hk hδ)) hκ)
  unfold wordDifferenceRadius
  rcases le_total 1 (sqrt ((2^(M.T+1)-1)*(k:ℝ)*δ)) with h | h
  · rw [min_eq_left h, one_pow, mul_one]
    exact (integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
      (integrable_const (2:ℝ)) (ae_of_all _ (wordDifferenceTest_properties M hF hb z).2)).trans_eq
        (by simp)
  · rw [min_eq_right h, Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ (2^(M.T+1)-1)*(k:ℝ)*δ by positivity]

theorem wordDifferenceRadius_nonneg (M : Model d) (k : ℕ) (δ : ℝ) :
    0 ≤ wordDifferenceRadius M k δ := le_min zero_le_one (Real.sqrt_nonneg _)

/-- The G4.29 second moment uses the envelope two before normalization. -/
theorem lpNorm_wordDifferenceTest_le (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (hδ : 0 ≤ δ) (z : WordDifferenceIndex m k j δ) :
    lpNorm (wordDifferenceTest M F z) 2 M.prior ≤ 2*wordDifferenceRadius M k δ := by
  let g := wordDifferenceTest M F z
  obtain ⟨hm,h⟩ := wordDifferenceTest_properties M hF hb z
  have hi : Integrable g M.prior :=
    .of_bound hm.aestronglyMeasurable 2 (ae_of_all _ h)
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg (by norm_num) (wordDifferenceRadius_nonneg M k δ))).mp
  rw [lpNorm_two_sq_eq_integral_sq _ hm]
  calc
    _ ≤ ∫ x, 2*|g x| ∂M.prior := integral_mono_of_nonneg
      (ae_of_all _ fun x => sq_nonneg _) (hi.abs.const_mul _) (ae_of_all _ fun x => by
        change (g x)^2 ≤ 2*|g x|
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _))
    _ = 2*∫ x, |g x| ∂M.prior := integral_const_mul _ _
    _ ≤ _ := by
      unfold g
      linarith only [integral_abs_wordDifferenceTest_le M hF hb hδ z]

end NestedSampling
