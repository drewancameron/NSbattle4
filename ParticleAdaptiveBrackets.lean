module

public import ParticleAdaptiveWords
import all RefreshWordBrackets

/-! # Mixed-word brackets with a free walk at each letter

G4.11–12 with two parameters per inflow. The strict outer cut and every
inner attempt share one mass cell. At its scheduled net point, form the
usual clipped bracket. A second expansion pays for the error of the whole
walk. Both expansions are pointwise, so boundary seeds need no exception.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.WalkFamily
variable {d m n j : ℕ} {M : Model d} {P : Type} (W : WalkFamily M P)

abbrev Code (j : ℕ) := (Fin W.rank → Fin (j+1)) × Bool × Fin (j+1)

private def codeOf (j : ℕ) : P × WordOp → W.Code j
  | (p, .cut a) => ((W.approx j p).choose, false, wordGridCell j a)
  | (p, .inflow a) => ((W.approx j p).choose, true, wordGridCell j a)

/-- Twice the sum of the strip constant and the walk error constant. -/
def widthFactor : ℝ := 2 * (wordBracketKappa M + W.K)

theorem widthFactor_nonneg : 0 ≤ W.widthFactor :=
  mul_nonneg (by norm_num) (add_nonneg (wordBracketKappa_nonneg M) W.K_nonneg)

def step (j : ℕ) (B : WordBracket d) (c : W.Code j) : WordBracket d :=
  ((W.schedule (W.net j c.1)).bracketStep B c.2.1 (wordGridLower j c.2.2)
    (wordGridUpper j c.2.2)).expand (fun _ => W.K * Real.sqrt (1 / ((j:ℝ)+1)))
      measurable_const (fun _ => mul_nonneg W.K_nonneg (Real.sqrt_nonneg _))

private theorem step_contains (j : ℕ) (B : WordBracket d) (p : P) (b : Bool)
    (a : Icc (0:ℝ) 1) {f : Point d → ℝ} (hf : Measurable f) (hB : B.Contains f) :
    (W.step j B ((W.approx j p).choose,b,wordGridCell j a)).Contains
      (refreshWordTest M (W.schedule p).moves f [wordLetter b a]) := by
  have hb := B.bound_of_contains hB
  apply WordBracket.expand_contains _ _ _ _
    ((W.schedule (W.center j p)).bracketStep_contains B b _ _ (wordGrid_covers j a) hf hB)
    (refreshWordTest_measurable_bound M _ (W.schedule p).markov_moves hf hb _).2
  intro x
  have h0 := mul_nonneg W.K_nonneg (Real.sqrt_nonneg (1 / ((j:ℝ)+1)))
  cases b
  · simpa only [wordLetter, Bool.false_eq_true, ↓reduceIte, refreshWordTest, sub_self,abs_zero]
      using h0
  · by_cases h : M.mass x < a
    · simpa [wordLetter,refreshWordTest,cutTest,h] using W.center_bound j p a hf hb x
    · simpa [wordLetter,refreshWordTest,cutTest,h] using h0

theorem width_step (j : ℕ) (B : WordBracket d) (c : W.Code j) :
    (W.step j B c).width M ≤ B.width M + W.widthFactor * Real.sqrt (1 / ((j:ℝ)+1)) := by
  let S := W.schedule (W.net j c.1)
  have hr : S.Reversible := W.reversible _
  have hL : S.WidthFactor 1 := by
    intro op f hm hb
    rw [one_mul]
    exact S.lpNorm_wordOp_le hr op hm hb
  have h := S.width_bracketStep_le (S.invariant_moves hr) hL B c.2.1 _ _ (wordGrid_ordered j c.2.2)
  rw [wordGrid_width,one_mul] at h
  refine (WordBracket.width_expand_le _ M _ _ _ (memLp_const _)).trans ?_
  refine (add_le_add h le_rfl).trans ?_
  rw [lpNorm_const (by norm_num) (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_of_nonneg (mul_nonneg W.K_nonneg (Real.sqrt_nonneg _)),widthFactor]
  exact le_of_eq (by ring)

def gridBracket (j : ℕ) (B : WordBracket d) : List (W.Code j) → WordBracket d
  | [] => B
  | c :: w => W.step j (gridBracket j B w) c

private theorem gridBracket_contains (j : ℕ) (B : WordBracket d) {f : Point d → ℝ}
    (hf : Measurable f) (hB : B.Contains f) (w : List (P × WordOp)) :
    (W.gridBracket j B (w.map (W.codeOf j))).Contains (W.wordTest f w) := by
  induction w with
  | nil => exact hB
  | cons op w ih =>
    have hm := (W.wordTest_properties hf (B.bound_of_contains hB) w).1
    obtain ⟨p,op⟩ := op
    cases op with
    | cut a => exact W.step_contains j _ p false a hm ih
    | inflow a => exact W.step_contains j _ p true a hm ih

theorem gridBracket_width (j : ℕ) (B : WordBracket d) (hB : B.width M = 0) (c : List (W.Code j)) :
    (W.gridBracket j B c).width M ≤ W.widthFactor * c.length * Real.sqrt (1 / ((j:ℝ)+1)) := by
  induction c with
  | nil => simp [gridBracket,hB]
  | cons op c ih =>
    refine (W.width_step j _ op).trans ((add_le_add ih le_rfl).trans ?_)
    rw [List.length_cons]
    push_cast
    exact le_of_eq (by ring)

abbrev Template (m n : ℕ) (ε : ℝ) :=
  WordTemplate m n (W.Code (wordGridLevel (W.widthFactor * n) ε))

def templateBracket (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    {ε : ℝ} (s : W.Template m n ε) : WordBracket d :=
  W.gridBracket _ (WordBracket.singleton (F s.1) (hf s.1) (hb s.1)) s.letters

theorem templateBracket_covers (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (i : Fin m) (w : List (P × WordOp)) (hw : w.length ≤ n) (ε : ℝ) :
    ∃ s : W.Template m n ε, (W.templateBracket F hf hb s).Contains (W.wordTest (F i) w) := by
  let j := wordGridLevel (W.widthFactor * n) ε
  obtain ⟨s,hi,hs⟩ := WordTemplate.exists_letters (α := W.Code j) (fun _ => 0,false,0) i
    (w.map (W.codeOf j)) (by simpa using hw)
  refine ⟨s,?_⟩
  unfold templateBracket
  rw [← hi,hs]
  exact W.gridBracket_contains j _ (hf s.1) (WordBracket.contains_singleton _ _ _) w

theorem templateBracket_width (F : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) {ε : ℝ} (s : W.Template m n ε) (hε : 0 < ε) :
    (W.templateBracket F hf hb s).width M ≤ ε := by
  refine (W.gridBracket_width _ _ (WordBracket.width_singleton _ _ _ _) s.letters).trans ?_
  refine le_trans ?_ (wordGrid_scaled_width (mul_nonneg W.widthFactor_nonneg (Nat.cast_nonneg n)) hε)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr s.length_letters) W.widthFactor_nonneg) (Real.sqrt_nonneg _)

/-- G4.12 with independently chosen schedules at every depth. -/
def fullWordSourceBrackets (F : Fin m → Point d → ℝ) (k : ℕ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (W.wordOrbitTest F (k := k)) (fun ℓ => W.Template m k (wordDyadicRadius ℓ)) where
  bracket _ := W.templateBracket F hf hb
  select ℓ z := (W.templateBracket_covers F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose
  covers ℓ z := (W.templateBracket_covers F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose_spec
  width_le ℓ s := W.templateBracket_width F hf hb s (wordDyadicRadius_pos ℓ)

/-- The exact count includes the unused template positions and the free
parameter even on the pure-cut letters. -/
theorem template_card (m n : ℕ) (ε : ℝ) :
    let j := wordGridLevel (W.widthFactor * n) ε
    Fintype.card (W.Template m n ε) = m * (n+1) * (2 * (j+1)^(W.rank+1))^n := by
  intro j
  change Fintype.card (WordTemplate m n (W.Code j)) = _
  rw [card_wordTemplate]
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    pow_succ (j+1) W.rank]
  ring_nf

def entropyConstant (m : ℕ) : ℝ :=
  ((W.rank:ℝ)+1) * (1 + Real.log m + Real.log 2 + Real.log (1+W.widthFactor^2)
    + 2*Real.log 2 + 2*Real.log 2)

theorem one_le_entropyConstant (m : ℕ) [NeZero m] : 1 ≤ W.entropyConstant m := by
  refine one_le_mul_of_one_le_of_one_le (by simp) ?_
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  linarith [Real.log_nonneg hm,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    Real.log_nonneg (by nlinarith [sq_nonneg W.widthFactor] : 1 ≤ 1+W.widthFactor^2)]

/-- A polynomial number of walk parameters per letter preserves quadratic
logarithmic entropy in the word depth. -/
theorem wordTemplate_log_card (m n ℓ : ℕ) (hm : 0 < m) :
    Real.log (Fintype.card (W.Template m n (wordDyadicRadius ℓ))) ≤
      W.entropyConstant m * (n+1)^2 * (ℓ+1) := by
  let j := wordGridLevel (W.widthFactor * n) (wordDyadicRadius ℓ)
  let R := W.rank+1
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hr : R ≠ 0 := Nat.succ_ne_zero _
  have hD := W.widthFactor_nonneg
  have hs : W.widthFactor * n ≤ W.widthFactor * 2^n :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le) hD
  have h := wordGrid_log_count hm' (q := 2) (by norm_num) (b := 2) (by norm_num)
    hD (by positivity) n ℓ hs
  have hm0 : 0 < (m:ℝ) := by positivity
  have hc : (Fintype.card (W.Template m n (wordDyadicRadius ℓ)) : ℝ) =
      m*(n+1)*(2*((j:ℝ)+1)^R)^n := by
    rw [W.template_card]
    push_cast
    rfl
  rw [hc]
  have hcard : (m:ℝ)*(n+1)*(2*((j:ℝ)+1)^R)^n ≤
      ((m:ℝ)*(n+1)*(2*((j:ℝ)+1))^n)^R := by
    rw [mul_pow _ _ R, ← pow_mul, mul_comm n R, pow_mul, mul_pow (2:ℝ) _ R]
    exact mul_le_mul (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hm' (by simp)) hr)
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) hr) (by positivity)) n)
      (by positivity) (by positivity)
  refine (Real.log_le_log (by positivity) hcard).trans ?_
  rw [Real.log_pow]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg R)).trans_eq ?_
  unfold entropyConstant R
  push_cast
  ring

end ParticleReview.WalkFamily
