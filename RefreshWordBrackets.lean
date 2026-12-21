module

public import RefreshWordContraction
public import RefreshOrbit
public import SourceChaining
import RefreshApplications

/-! # Pointwise mixed-word brackets for an ordered schedule (G3.18, G4.12)

Each letter takes its strict cut and all its attempts from a single cell.
Prior-invariant moves suffice on a finer grid via the G3.18 geometric recurrence.
For reversible moves the original G4.12 grid applies by prior L² contraction.
Both grids give the same quadratic logarithmic entropy bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.RefreshSchedule
variable {d m n : ℕ} {M : Model d} (S : RefreshSchedule M)

def mapOp (B : WordBracket d) (op : WordOp) : WordBracket d where
  lower := refreshWordTest M S.moves B.lower [op]
  upper := refreshWordTest M S.moves B.upper [op]
  measurable_lower := (refreshWordTest_measurable_bound M S.moves S.markov_moves
    B.measurable_lower B.bound_lower [op]).1
  measurable_upper := (refreshWordTest_measurable_bound M S.moves S.markov_moves
    B.measurable_upper B.bound_upper [op]).1
  bound_lower := (refreshWordTest_measurable_bound M S.moves S.markov_moves
    B.measurable_lower B.bound_lower [op]).2
  bound_upper := (refreshWordTest_measurable_bound M S.moves S.markov_moves
    B.measurable_upper B.bound_upper [op]).2
  ordered := S.wordOp_mono op B.measurable_lower B.measurable_upper B.bound_lower B.bound_upper B.ordered

private theorem mapOp_contains (B : WordBracket d) (op : WordOp)
    {f : Point d → ℝ} (hf : Measurable f) (hB : B.Contains f) :
    (S.mapOp B op).Contains (refreshWordTest M S.moves f [op]) := by
  intro x
  exact ⟨S.wordOp_mono op B.measurable_lower hf B.bound_lower (B.bound_of_contains hB)
    (fun y => (hB y).1) x, S.wordOp_mono op hf B.measurable_upper (B.bound_of_contains hB)
    B.bound_upper (fun y => (hB y).2) x⟩

def bracketStep (B : WordBracket d) (inflow : Bool) (l u : Icc (0:ℝ) 1) :
    WordBracket d :=
  (S.mapOp B (wordLetter inflow l)).expand (refreshCutoffEnvelope M S.moves l u)
    (refreshCutoffEnvelope_properties M S.moves S.markov_moves l u).1
    (fun x => ((refreshCutoffEnvelope_properties M S.moves S.markov_moves l u).2 x).1)

private theorem bracketStep_contains (B : WordBracket d) (inflow : Bool) (l u : Icc (0:ℝ) 1)
    {a : Icc (0:ℝ) 1} (ha : a.val ∈ Icc l.val u.val)
    {f : Point d → ℝ} (hf : Measurable f) (hB : B.Contains f) :
    (S.bracketStep B inflow l u).Contains (refreshWordTest M S.moves f [wordLetter inflow a]) := by
  have hb := B.bound_of_contains hB
  apply WordBracket.expand_contains _ _ _ _ (S.mapOp_contains B _ hf hB)
    (refreshWordTest_measurable_bound M S.moves S.markov_moves hf hb [wordLetter inflow a]).2
  exact S.abs_wordLetter_sub_le inflow ha
    (show l.val ∈ Icc l.val u.val from ⟨le_rfl, ha.1.trans ha.2⟩) hf hb

def gridBracket (j : ℕ) (B : WordBracket d) :
    List (Fin (j+1) ⊕ Fin (j+1)) → WordBracket d
  | [] => B
  | .inl i :: c => S.bracketStep (gridBracket j B c) false (wordGridLower j i) (wordGridUpper j i)
  | .inr i :: c => S.bracketStep (gridBracket j B c) true (wordGridLower j i) (wordGridUpper j i)

private theorem gridBracket_contains (j : ℕ) (B : WordBracket d) {f : Point d → ℝ}
    (hf : Measurable f) (hB : B.Contains f) (w : List WordOp) :
    (S.gridBracket j B (encodeWord (wordGridCell j) w)).Contains (refreshWordTest M S.moves f w) := by
  induction w with
  | nil => exact hB
  | cons op w ih =>
    have hm := (refreshWordTest_measurable_bound M S.moves S.markov_moves hf (B.bound_of_contains hB) w).1
    cases op with
    | cut a => exact S.bracketStep_contains _ false _ _ (wordGrid_covers j a) hm ih
    | inflow a => exact S.bracketStep_contains _ true _ _ (wordGrid_covers j a) hm ih

private def WidthFactor (b : ℝ) : Prop :=
  ∀ (op : WordOp) (f : Point d → ℝ), Measurable f → (∀ x, |f x| ≤ 2) →
    lpNorm (refreshWordTest M S.moves f [op]) 2 M.prior ≤ b * lpNorm f 2 M.prior

private theorem width_bracketStep_le (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    {b : ℝ} (hL : S.WidthFactor b) (B : WordBracket d) (inflow : Bool)
    (l u : Icc (0:ℝ) 1) (hlu : l ≤ u) :
    (S.bracketStep B inflow l u).width M ≤ b * B.width M +
      2 * wordBracketKappa M * Real.sqrt (u.val-l.val) := by
  let op := wordLetter inflow l
  have h₁ : (S.mapOp B op).width M ≤ b * B.width M := by
    have hb (x) : |B.upper x - B.lower x| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [B.bound_upper x,B.bound_lower x])
    change lpNorm (fun x => refreshWordTest M S.moves B.upper [op] x -
      refreshWordTest M S.moves B.lower [op] x) 2 M.prior ≤ _
    rw [← S.wordOp_sub op B.measurable_upper B.measurable_lower B.bound_upper B.bound_lower]
    exact hL op _ (B.measurable_upper.sub B.measurable_lower) hb
  obtain ⟨hm,hh⟩ := refreshCutoffEnvelope_properties M S.moves S.markov_moves l u
  have hE : MemLp (refreshCutoffEnvelope M S.moves l u) 2 M.prior :=
    .of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun x =>
      (abs_of_nonneg (hh x).1).trans_le (hh x).2)
  have h₂ := lpNorm_refreshCutoffEnvelope_le M S.moves S.markov_moves hInv
    l.2.1 (show l.val ≤ u.val from hlu) u.2.2
  rw [S.length_moves] at h₂
  refine (WordBracket.width_expand_le (S.mapOp B op) M _ hm (fun x => (hh x).1) hE).trans ?_
  rw [mul_assoc 2]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))

/-- Use the same clipped construction for both the additive and geometric recurrences. -/
private theorem gridBracket_width (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    {b : ℝ} (hb : 0 ≤ b) (hL : S.WidthFactor b)
    (D : ℕ → ℝ) (hD : 0 ≤ D 0) (hrec : ∀ k, b*D k + 2*wordBracketKappa M ≤ D (k+1))
    (j : ℕ) (B : WordBracket d) (hB : B.width M = 0) (c : List (Fin (j+1) ⊕ Fin (j+1))) :
    (S.gridBracket j B c).width M ≤ D c.length * Real.sqrt (1 / ((j:ℝ)+1)) := by
  induction c with
  | nil =>
    rw [gridBracket,hB,List.length_nil]
    positivity
  | cons op c ih =>
    have hstep (u : Bool) (i : Fin (j+1)) :
        (S.bracketStep (S.gridBracket j B c) u (wordGridLower j i) (wordGridUpper j i)).width M ≤
          D (c.length+1) * Real.sqrt (1 / ((j:ℝ)+1)) := by
      refine (S.width_bracketStep_le hInv hL _ _ _ _ (wordGrid_ordered j i)).trans ?_
      rw [wordGrid_width]
      refine (add_le_add (mul_le_mul_of_nonneg_left ih hb) le_rfl).trans ?_
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hrec _) (Real.sqrt_nonneg _)
    cases op with
    | inl i => exact hstep false i
    | inr i => exact hstep true i

abbrev Template (m n j : ℕ) :=
  WordTemplate m n (Fin (j+1) ⊕ Fin (j+1))

def templateBracket (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    {j : ℕ} (s : Template m n j) : WordBracket d :=
  S.gridBracket j (WordBracket.singleton (F s.1) (hf s.1) (hb s.1)) s.letters

theorem templateBracket_covers (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (i : Fin m) (w : List WordOp) (hw : w.length ≤ n) (j : ℕ) :
    ∃ s : Template m n j,
      (S.templateBracket F hf hb s).Contains (refreshWordTest M S.moves (F i) w) := by
  obtain ⟨s,hi,hs⟩ := WordTemplate.exists_letters (α := Fin (j+1) ⊕ Fin (j+1)) (.inl 0) i
    (encodeWord (wordGridCell j) w) (by simpa [encodeWord] using hw)
  refine ⟨s,?_⟩
  unfold templateBracket
  rw [← hi,hs]
  exact S.gridBracket_contains j _ (hf s.1) (WordBracket.contains_singleton _ _ _) w

private theorem templateBracket_width (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    {b : ℝ} (hb : 0 ≤ b) (hL : S.WidthFactor b)
    (D : ℕ → ℝ) (hD : 0 ≤ D 0) (hrec : ∀ k, b*D k + 2*wordBracketKappa M ≤ D (k+1))
    (hmono : Monotone D) (F : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (hF : ∀ i x, |F i x| ≤ 1) {ε : ℝ} (s : Template m n (wordGridLevel (D n) ε))
    (hε : 0 < ε) : (S.templateBracket F hf hF s).width M ≤ ε := by
  refine (S.gridBracket_width hInv hb hL D hD hrec _ _ (WordBracket.width_singleton _ _ _ _)
    s.letters).trans ?_
  exact (mul_le_mul_of_nonneg_right (hmono s.length_letters) (Real.sqrt_nonneg _)).trans
    (wordGrid_scaled_width (hD.trans (hmono (Nat.zero_le n))) hε)

def fullWordTemplateBracket (F : Fin m → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) {ε : ℝ} (s : FullWordTemplate M m n ε) : WordBracket d :=
  S.templateBracket F hf hb s

theorem fullWordTemplateBracket_covers (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) (i : Fin m)
    (w : List WordOp) (hw : w.length ≤ n) (ε : ℝ) :
    ∃ s : FullWordTemplate M m n ε,
      (S.fullWordTemplateBracket F hf hb s).Contains (refreshWordTest M S.moves (F i) w) :=
  S.templateBracket_covers F hf hb i w hw _

theorem fullWordTemplateBracket_width (hrev : S.Reversible) (F : Fin m → Point d → ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    {ε : ℝ} (s : FullWordTemplate M m n ε) (hε : 0 < ε) :
    (S.fullWordTemplateBracket F hf hb s).width M ≤ ε := by
  have hκ := wordBracketKappa_nonneg M
  have hL : S.WidthFactor 1 := by
    intro op f hm h
    rw [one_mul]
    exact S.lpNorm_wordOp_le hrev op hm h
  exact S.templateBracket_width (S.invariant_moves hrev) zero_le_one hL
    (fun k => 2 * (k:ℝ) * wordBracketKappa M) (by simp)
    (fun k => by push_cast; linarith) (by intro a b h; dsimp; gcongr)
    F hf hb s hε

/-- G4.12 on the original uniform grid, with its exact finite count. -/
def fullWordSourceBrackets_of_reversible (hrev : S.Reversible)
    (F : Fin m → Point d → ℝ) (k : ℕ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (S.wordOrbitTest F (k := k)) (fun ℓ => FullWordTemplate M m k (wordDyadicRadius ℓ)) where
  bracket _ := S.fullWordTemplateBracket F hf hb
  select ℓ z := (S.fullWordTemplateBracket_covers F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose
  covers ℓ z := (S.fullWordTemplateBracket_covers F hf hb z.1 z.2.val z.2.property (wordDyadicRadius ℓ)).choose_spec
  width_le ℓ s := S.fullWordTemplateBracket_width hrev F hf hb s (wordDyadicRadius_pos ℓ)

/-- This finer grid allows the geometric width growth from G3.18 even when
strict censoring destroys stationarity. -/
def invariantGridScale (M : Model d) (k : ℕ) : ℝ :=
  2 * wordBracketKappa M * (wordBracketKappa M)^k

abbrev InvariantWordTemplate (M : Model d) (m n : ℕ) (ε : ℝ) :=
  let j := wordGridLevel (invariantGridScale M n) ε
  WordTemplate m n (Fin (j+1) ⊕ Fin (j+1))

private theorem base_add_one_le_kappa (M : Model d) :
    inflowBracketBase M + 1 ≤ wordBracketKappa M := by
  have h : (2:ℝ) ≤ 2^M.T := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) M.T_pos
  have h' : inflowBracketBase M ≤ (2:ℝ)^M.T :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [wordBracketKappa,pow_succ]
  linarith

private theorem one_le_kappa (M : Model d) : 1 ≤ wordBracketKappa M := by
  linarith [base_add_one_le_kappa M, one_lt_inflowBracketBase M]

private theorem invariantGridScale_recurrence (M : Model d) (k : ℕ) :
    inflowBracketBase M * invariantGridScale M k + 2 * wordBracketKappa M ≤
      invariantGridScale M (k+1) := by
  have hκ := wordBracketKappa_nonneg M
  have hs : 2 * wordBracketKappa M ≤ invariantGridScale M k :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_kappa M))
  calc
    _ ≤ (inflowBracketBase M + 1) * invariantGridScale M k := by rw [add_mul,one_mul]; gcongr
    _ ≤ wordBracketKappa M * invariantGridScale M k :=
      mul_le_mul_of_nonneg_right (base_add_one_le_kappa M) ((by positivity : 0 ≤ 2*wordBracketKappa M).trans hs)
    _ = _ := by unfold invariantGridScale; rw [pow_succ]; ring

/-- A dyadic bracket selection for all signed Borel leaves with unit envelope.
Each ordered move need only preserve the prior before strict censoring. -/
def fullWordSourceBrackets (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (F : Fin m → Point d → ℝ) (k : ℕ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (S.wordOrbitTest F (k := k))
      (fun ℓ => InvariantWordTemplate M m k (wordDyadicRadius ℓ)) where
  bracket _ := S.templateBracket F hf hb
  select ℓ z := (S.templateBracket_covers F hf hb z.1 z.2.val z.2.property
    (wordGridLevel (invariantGridScale M k) (wordDyadicRadius ℓ))).choose
  covers ℓ z := (S.templateBracket_covers F hf hb z.1 z.2.val z.2.property
    (wordGridLevel (invariantGridScale M k) (wordDyadicRadius ℓ))).choose_spec
  width_le ℓ s := by
    have hκ := wordBracketKappa_nonneg M
    have hL : S.WidthFactor (inflowBracketBase M) :=
      fun op _ hm h => S.lpNorm_wordOp_le_invariant hInv op hm h
    exact S.templateBracket_width hInv (Real.sqrt_nonneg _) hL (invariantGridScale M)
      (by unfold invariantGridScale; positivity) (invariantGridScale_recurrence M)
      (fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_kappa M) h) (by positivity))
      F hf hb s (wordDyadicRadius_pos ℓ)

/-- Refining the grid exponentially in depth preserves the logarithmic
G4.12 bound, including the original coefficient. -/
theorem invariantWordTemplate_log_card (M : Model d) (m n ℓ : ℕ) (hm : 0 < m) :
    Real.log (Fintype.card (InvariantWordTemplate M m n (wordDyadicRadius ℓ))) ≤
      fullWordEntropyConstant M m * (n+1)^2 * (ℓ+1) := by
  let j := wordGridLevel (invariantGridScale M n) (wordDyadicRadius ℓ)
  have he : (Fintype.card (InvariantWordTemplate M m n (wordDyadicRadius ℓ)) : ℝ) =
      m*(n+1)*(2*((j:ℝ)+1))^n := by
    change (Fintype.card (WordTemplate m n (Fin (j+1) ⊕ Fin (j+1))) : ℝ) = _
    rw [card_wordTemplate]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_mul,Nat.cast_add_one,Nat.cast_pow,Nat.cast_add]
    ring
  rw [he]
  have hκ := one_le_kappa M
  have hmn : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h := wordGrid_log_count hmn (q := 2) (by norm_num) hκ
    (d := 2*wordBracketKappa M) (by positivity) (D := invariantGridScale M n)
    (by unfold invariantGridScale; positivity) n ℓ le_rfl
  rw [show (2*wordBracketKappa M)^2 = 4*(wordBracketKappa M)^2 by ring] at h
  refine h.trans ?_
  unfold fullWordEntropyConstant
  have hlog := Real.log_le_log (by positivity : 0 < wordBracketKappa M)
    (show wordBracketKappa M ≤ 1+4*(wordBracketKappa M)^2 by nlinarith)
  gcongr
  linarith [Real.log_nonneg hmn,Real.log_le_sub_one_of_pos (x := 2) (by norm_num),
    Real.log_nonneg hκ]

end NestedSampling.RefreshSchedule
