module

public import WordBracket
public import WordParameterGrid

/-! # Finite clipped bracketing covers of the physical word classes (G3.19, G3.27) -/

@[expose] public section
noncomputable section
open Set
namespace NestedSampling

variable {d : ℕ}

def wordBracketKappa (M : Model d) : ℝ := (2:ℝ)^(M.T+1)-1

theorem wordBracketKappa_nonneg (M : Model d) : 0 ≤ wordBracketKappa M :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

/-- All words through depth n can use the same grid. Each inflow uses a
single cell for both the strict cutoff and the replacement kernel. -/
def wordBracketGrid (M : Model d) (n : ℕ) (ε : ℝ) : ℕ :=
  wordGridLevel (2 * n * wordBracketKappa M) ε

abbrev FullWordTemplate (M : Model d) (m n : ℕ) (ε : ℝ) :=
  WordTemplate m n (Fin (wordBracketGrid M n ε + 1) ⊕ Fin (wordBracketGrid M n ε + 1))

abbrev InflowWordTemplate (M : Model d) (m n : ℕ) (ε : ℝ) :=
  WordTemplate m n (Fin (wordBracketGrid M n ε + 1))

variable {m n : ℕ} {ε : ℝ}

def gridBracket (M : Model d) (j : ℕ) {m : ℕ} (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (i : Fin m)
    (c : List (Fin (j+1) ⊕ Fin (j+1))) : WordBracket d :=
  wordBracket M (wordGridLower j) (wordGridUpper j) (wordGrid_ordered j)
    (WordBracket.singleton (F i) (hf i) (hb i)) c

def fullWordTemplateBracket (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (s : FullWordTemplate M m n ε) : WordBracket d :=
  gridBracket M _ F hf hb s.1 s.letters

def inflowWordTemplateBracket (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (s : InflowWordTemplate M m n ε) : WordBracket d :=
  gridBracket M _ F hf hb s.1 (s.letters.map Sum.inr)

private theorem gridBracket_contains (M : Model d) (j : ℕ) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (i : Fin m) (w : List WordOp) :
    (gridBracket M j F hf hb i (encodeWord (wordGridCell j) w)).Contains (wordTest M (F i) w) :=
  wordBracket_contains_encodeWord M _ _ _ _ (wordGrid_covers j) _ (hf i)
    (WordBracket.contains_singleton _ _ _) w

/-- For every signed leaf and every actual C/H word, this template contains
the test at all physical points, including the cutoff shells. -/
theorem fullWordTemplateBracket_covers (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (i : Fin m)
    (w : List WordOp) (hw : w.length ≤ n) (ε : ℝ) :
    ∃ s : FullWordTemplate M m n ε,
      (fullWordTemplateBracket M F hf hb s).Contains (wordTest M (F i) w) := by
  let j := wordBracketGrid M n ε
  obtain ⟨s,hi,hs⟩ := WordTemplate.exists_letters (α := Fin (j+1) ⊕ Fin (j+1)) (.inl 0) i
    (encodeWord (wordGridCell j) w) (by simpa [encodeWord] using hw)
  refine ⟨s,?_⟩
  unfold fullWordTemplateBracket
  rw [hi,hs]
  exact gridBracket_contains M j F hf hb i w

theorem inflowWordTemplateBracket_covers (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (i : Fin m)
    (a : List (Icc (0:ℝ) 1)) (ha : a.length ≤ n) (ε : ℝ) :
    ∃ s : InflowWordTemplate M m n ε,
      (inflowWordTemplateBracket M F hf hb s).Contains (wordTest M (F i) (a.map WordOp.inflow)) := by
  let j := wordBracketGrid M n ε
  obtain ⟨s,hi,hs⟩ := WordTemplate.exists_letters (0 : Fin (j+1)) i
    (a.map (wordGridCell j)) (by simpa using ha)
  refine ⟨s,?_⟩
  unfold inflowWordTemplateBracket
  rw [hi,hs]
  simpa [encodeWord,List.map_map,Function.comp_def] using gridBracket_contains M j F hf hb i (a.map WordOp.inflow)

private theorem gridBracket_width_le (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (i : Fin m) (hε : 0 < ε)
    (c : List (Fin (wordBracketGrid M n ε+1) ⊕ Fin (wordBracketGrid M n ε+1))) (hc : c.length ≤ n) :
    (gridBracket M _ F hf hb i c).width M ≤ ε := by
  let j := wordBracketGrid M n ε
  have h := wordBracket_width_le M _ _ (wordGrid_ordered j) (WordBracket.singleton (F i) (hf i) (hb i)) c
    (by positivity : 0 ≤ 1 / ((j:ℝ)+1)) (fun i => (wordGrid_width j i).le)
  rw [WordBracket.width_singleton, zero_add] at h
  have hκ := wordBracketKappa_nonneg M
  refine h.trans (le_trans ?_ (wordGrid_scaled_width (D := 2*n*wordBracketKappa M) (by positivity) hε))
  change 2*(c.length:ℝ)*wordBracketKappa M * Real.sqrt (1/((j:ℝ)+1)) ≤
    2*(n:ℝ)*wordBracketKappa M * Real.sqrt (1/((j:ℝ)+1))
  gcongr

theorem fullWordTemplateBracket_width (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (s : FullWordTemplate M m n ε) (hε : 0 < ε) :
    (fullWordTemplateBracket M F hf hb s).width M ≤ ε :=
  gridBracket_width_le M F hf hb s.1 hε _ s.length_letters

theorem inflowWordTemplateBracket_width (M : Model d) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (s : InflowWordTemplate M m n ε) (hε : 0 < ε) :
    (inflowWordTemplateBracket M F hf hb s).width M ≤ ε :=
  gridBracket_width_le M F hf hb s.1 hε _ (by simpa using s.length_letters)

private theorem card_fullWordTemplate_eq (M : Model d) (m n : ℕ) (ε : ℝ) :
    (Fintype.card (FullWordTemplate M m n ε) : ℝ) =
      m*(n+1)*(2*((wordBracketGrid M n ε:ℝ)+1))^n := by
  unfold FullWordTemplate
  rw [card_wordTemplate]
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_mul,Nat.cast_add_one,Nat.cast_pow,Nat.cast_add]
  ring

private theorem card_inflowWordTemplate_eq (M : Model d) (m n : ℕ) (ε : ℝ) :
    (Fintype.card (InflowWordTemplate M m n ε) : ℝ) =
      m*(n+1)*((wordBracketGrid M n ε:ℝ)+1)^n := by
  unfold InflowWordTemplate
  rw [card_wordTemplate]
  simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_add_one,Nat.cast_pow]

/-- The finite G3.27 cover has no more than the stated number of brackets. -/
theorem card_fullWordTemplate_le (M : Model d) (m n : ℕ) (ε : ℝ) :
    (Fintype.card (FullWordTemplate M m n ε) : ℝ) ≤
      m*(n+1)*2^n*(1+4*(wordBracketKappa M)^2*n^2/ε^2)^n := by
  rw [card_fullWordTemplate_eq, mul_pow]
  have hj := wordGrid_size (2*n*wordBracketKappa M) ε
  rw [show ((2*(n:ℝ)*wordBracketKappa M)/ε)^2 = 4*(wordBracketKappa M)^2*n^2/ε^2 by ring] at hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj n) (by positivity)

/-- The G3.18 geometric factor, written as the square root of 2^T. -/
def inflowBracketBase (M : Model d) : ℝ := Real.sqrt ((2:ℝ)^M.T)

theorem one_lt_inflowBracketBase (M : Model d) : 1 < inflowBracketBase M := by
  have h : 1 < (2:ℝ)^M.T := one_lt_pow₀ (by norm_num) M.T_pos.ne'
  simpa [inflowBracketBase] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) h

def inflowBracketScale (M : Model d) : ℝ := 2*wordBracketKappa M/(inflowBracketBase M-1)

theorem inflowBracketScale_nonneg (M : Model d) : 0 ≤ inflowBracketScale M :=
  div_nonneg (mul_nonneg (by norm_num) (wordBracketKappa_nonneg M)) (sub_nonneg.mpr (one_lt_inflowBracketBase M).le)

private theorem inflowBracket_scale_bound (M : Model d) (n : ℕ) :
    2*(n:ℝ)*wordBracketKappa M ≤ inflowBracketScale M*(inflowBracketBase M)^n :=
  wordBracket_linear_le_geometric n (wordBracketKappa_nonneg M) (one_lt_inflowBracketBase M)

/-- One operator template per depth for the H-only orbit of two signed leaves. -/
theorem card_inflowWordTemplate_le (M : Model d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Fintype.card (InflowWordTemplate M 2 n ε) : ℝ) ≤
      2*(n+1)*(1+(inflowBracketScale M)^2*(inflowBracketBase M)^(2*n)/ε^2)^n := by
  rw [card_inflowWordTemplate_eq]
  norm_num only [Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  refine (wordGrid_size _ _).trans (add_le_add_right ?_ 1)
  rw [show (inflowBracketScale M)^2*(inflowBracketBase M)^(2*n)/ε^2 =
      ((inflowBracketScale M*(inflowBracketBase M)^n)/ε)^2 by rw [div_pow,mul_pow,← pow_mul]; ring_nf]
  have hκ := wordBracketKappa_nonneg M
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (inflowBracket_scale_bound M n) hε.le) 2

/-- Equation G3.19's dyadic entropy coefficient. -/
def inflowEntropyConstant (M : Model d) : ℝ :=
  10 + Real.log (1+(inflowBracketScale M)^2) + 2*Real.log (inflowBracketBase M) + 2*Real.log 2

theorem inflowWordTemplate_log_card (M : Model d) (n ℓ : ℕ) :
    Real.log (Fintype.card (InflowWordTemplate M 2 n (wordDyadicRadius ℓ))) ≤
      inflowEntropyConstant M * (n+1)^2 * (ℓ+1) := by
  rw [card_inflowWordTemplate_eq]
  have hκ := wordBracketKappa_nonneg M
  have h := wordGrid_log_count (m := 2) (q := 1) (by norm_num) le_rfl (one_lt_inflowBracketBase M).le
    (inflowBracketScale_nonneg M) (by positivity) n ℓ (inflowBracket_scale_bound M n)
  simp only [one_mul,Real.log_one,add_zero] at h
  refine h.trans ?_
  unfold inflowEntropyConstant
  gcongr
  linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]

/-- Equation G3.27's dyadic entropy coefficient for m normalized leaves. -/
def fullWordEntropyConstant (M : Model d) (m : ℕ) : ℝ :=
  10*(1 + Real.log (m:ℝ) + Real.log (1+4*(wordBracketKappa M)^2))

theorem fullWordTemplate_log_card (M : Model d) (m n ℓ : ℕ) (hm : 0 < m) :
    Real.log (Fintype.card (FullWordTemplate M m n (wordDyadicRadius ℓ))) ≤
      fullWordEntropyConstant M m * (n+1)^2 * (ℓ+1) := by
  rw [card_fullWordTemplate_eq]
  have hκ := wordBracketKappa_nonneg M
  have hmn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by
    have h := one_add_mul_sub_le_pow (a := (2:ℝ)) (by norm_num) n
    linarith
  have hs : 2*(n:ℝ)*wordBracketKappa M ≤ (2*wordBracketKappa M)*2^n := by
    nlinarith [mul_le_mul_of_nonneg_right hn hκ]
  have h := wordGrid_log_count hmn (q := 2) (by norm_num) (b := 2) (by norm_num)
    (by positivity) (by positivity) n ℓ hs
  rw [show (2*wordBracketKappa M)^2 = 4*(wordBracketKappa M)^2 by ring] at h
  refine h.trans ?_
  unfold fullWordEntropyConstant
  gcongr
  linarith [Real.log_nonneg hmn,Real.log_le_sub_one_of_pos (x := 2) (by norm_num),
    Real.log_nonneg (x := 1+4*(wordBracketKappa M)^2) (by nlinarith [sq_nonneg (wordBracketKappa M)])]

end NestedSampling
