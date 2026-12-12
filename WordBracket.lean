module

public import WordContraction
public import WordCellEnvelope

/-! # Clipped brackets for shared-cell cut and inflow words (G3.18, G3.27) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- Borel endpoints in the unit envelope with pointwise order at every physical seed. -/
structure WordBracket (d : ℕ) where
  lower : Point d → ℝ
  upper : Point d → ℝ
  measurable_lower : Measurable lower
  measurable_upper : Measurable upper
  bound_lower : ∀ x, |lower x| ≤ 1
  bound_upper : ∀ x, |upper x| ≤ 1
  ordered : lower ≤ upper

namespace WordBracket

def Contains (B : WordBracket d) (f : Point d → ℝ) : Prop :=
  ∀ x, B.lower x ≤ f x ∧ f x ≤ B.upper x

def width (B : WordBracket d) (M : Model d) : ℝ :=
  lpNorm (fun x => B.upper x - B.lower x) 2 M.prior

theorem bound_of_contains (B : WordBracket d) {f : Point d → ℝ} (hf : B.Contains f)
    (x : Point d) : |f x| ≤ 1 := abs_le.mpr
  ⟨(abs_le.mp (B.bound_lower x)).1.trans (hf x).1, (hf x).2.trans (abs_le.mp (B.bound_upper x)).2⟩

theorem memLp_width (B : WordBracket d) (M : Model d) :
    MemLp (fun x => B.upper x - B.lower x) 2 M.prior := by
  exact (MemLp.of_bound B.measurable_upper.aestronglyMeasurable 1 (ae_of_all _ B.bound_upper)).sub
    (MemLp.of_bound B.measurable_lower.aestronglyMeasurable 1 (ae_of_all _ B.bound_lower))

/-- The bracket consisting of a single physical leaf. -/
def singleton (f : Point d → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : WordBracket d :=
  ⟨f, f, hf, hf, hb, hb, le_rfl⟩

@[simp] theorem width_singleton (M : Model d) (f : Point d → ℝ) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) : (singleton f hf hb).width M = 0 := by
  simp [width,singleton, lpNorm]

theorem contains_singleton (f : Point d → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (singleton f hf hb).Contains f := fun _ => ⟨le_rfl,le_rfl⟩

/-- Widen each endpoint by e and clip to [-1,1]. -/
def expand (B : WordBracket d) (e : Point d → ℝ) (he : Measurable e) (hp : 0 ≤ e) :
    WordBracket d where
  lower x := max (-1) (B.lower x - e x)
  upper x := min 1 (B.upper x + e x)
  measurable_lower := measurable_const.max (B.measurable_lower.sub he)
  measurable_upper := measurable_const.min (B.measurable_upper.add he)
  bound_lower x := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num)
    (by linarith [(abs_le.mp (B.bound_lower x)).2, show (0:ℝ) ≤ e x from hp x])⟩
  bound_upper x := abs_le.mpr ⟨le_min (by norm_num)
    (by linarith [(abs_le.mp (B.bound_upper x)).1, show (0:ℝ) ≤ e x from hp x]), min_le_left _ _⟩
  ordered x := max_le (le_min (by norm_num) (by linarith [(abs_le.mp (B.bound_upper x)).1, show (0:ℝ) ≤ e x from hp x]))
    (le_min (by linarith [(abs_le.mp (B.bound_lower x)).2, show (0:ℝ) ≤ e x from hp x]) (by linarith [B.ordered x, show (0:ℝ) ≤ e x from hp x]))

theorem expand_contains (B : WordBracket d) (e : Point d → ℝ) (he : Measurable e) (hp : 0 ≤ e)
    {f g : Point d → ℝ} (hg : B.Contains g) (hf : ∀ x, |f x| ≤ 1)
    (hfg : ∀ x, |f x - g x| ≤ e x) : (B.expand e he hp).Contains f := by
  intro x
  obtain ⟨hl,hu⟩ := abs_le.mp (hfg x)
  exact ⟨max_le (abs_le.mp (hf x)).1 (by linarith [(hg x).1]),
    le_min (abs_le.mp (hf x)).2 (by linarith [(hg x).2])⟩

theorem width_expand_le (B : WordBracket d) (M : Model d) (e : Point d → ℝ)
    (he : Measurable e) (hp : 0 ≤ e) (hE : MemLp e 2 M.prior) :
    (B.expand e he hp).width M ≤ B.width M + 2 * lpNorm e 2 M.prior := by
  let D := fun x => B.upper x - B.lower x
  have hD : MemLp D 2 M.prior := B.memLp_width M
  apply (lpNorm_mono_real ((hD.add hE).add hE) (f := fun x =>
    (B.expand e he hp).upper x - (B.expand e he hp).lower x) (fun x => ?_)).trans
  · have h₁ := lpNorm_add_le (hD.add hE) (g := e) (by norm_num)
    have h₂ := lpNorm_add_le hD (g := e) (by norm_num)
    change _ ≤ lpNorm D 2 M.prior + 2 * _
    linarith
  · rw [Real.norm_of_nonneg (sub_nonneg.mpr ((B.expand e he hp).ordered x))]
    change min 1 (B.upper x + e x) - max (-1) (B.lower x - e x) ≤ (B.upper x - B.lower x + e x) + e x
    linarith [min_le_right 1 (B.upper x + e x),le_max_right (-1) (B.lower x - e x)]

/-- Apply one fixed cut or inflow to both endpoints. -/
def mapOp (B : WordBracket d) (M : Model d) (op : WordOp) : WordBracket d where
  lower := wordTest M B.lower [op]
  upper := wordTest M B.upper [op]
  measurable_lower := (wordTest_measurable_bound M B.measurable_lower B.bound_lower [op]).1
  measurable_upper := (wordTest_measurable_bound M B.measurable_upper B.bound_upper [op]).1
  bound_lower := (wordTest_measurable_bound M B.measurable_lower B.bound_lower [op]).2
  bound_upper := (wordTest_measurable_bound M B.measurable_upper B.bound_upper [op]).2
  ordered := wordOp_mono M op B.measurable_lower B.measurable_upper B.bound_lower B.bound_upper B.ordered

theorem mapOp_contains (B : WordBracket d) (M : Model d) (op : WordOp)
    {f : Point d → ℝ} (hf : Measurable f) (hB : B.Contains f) :
    (B.mapOp M op).Contains (wordTest M f [op]) := by
  intro x
  exact ⟨wordOp_mono M op B.measurable_lower hf B.bound_lower (B.bound_of_contains hB)
    (fun y => (hB y).1) x, wordOp_mono M op hf B.measurable_upper (B.bound_of_contains hB)
    B.bound_upper (fun y => (hB y).2) x⟩

theorem width_mapOp_le (B : WordBracket d) (M : Model d) (op : WordOp) :
    (B.mapOp M op).width M ≤ B.width M := by
  have hb (x) : |B.upper x - B.lower x| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [B.bound_upper x,B.bound_lower x])
  unfold width
  change lpNorm (fun x => wordTest M B.upper [op] x - wordTest M B.lower [op] x) 2 M.prior ≤ _
  rw [← wordOp_sub M op B.measurable_upper B.measurable_lower B.bound_upper B.bound_lower]
  exact lpNorm_wordOp_le M op (B.measurable_upper.sub B.measurable_lower) hb

/-- A letter uses the lower endpoint as reference for both its cut and kernel. -/
def step (B : WordBracket d) (M : Model d) (inflow : Bool) (l u : Icc (0:ℝ) 1) :
    WordBracket d :=
  (B.mapOp M (wordLetter inflow l)).expand (wordCellEnvelope M l u)
    (wordCellEnvelope_properties M l u).1 (fun x => ((wordCellEnvelope_properties M l u).2 x).1)

theorem step_contains (B : WordBracket d) (M : Model d) (inflow : Bool) (l u : Icc (0:ℝ) 1)
    {a : Icc (0:ℝ) 1} (ha : a.val ∈ Icc l.val u.val)
    {f : Point d → ℝ} (hf : Measurable f) (hB : B.Contains f) :
    (B.step M inflow l u).Contains (wordTest M f [wordLetter inflow a]) := by
  have hb := B.bound_of_contains hB
  apply expand_contains _ _ _ _ (B.mapOp_contains M _ hf hB)
    (wordTest_measurable_bound M hf hb [wordLetter inflow a]).2
  intro x
  simpa only [one_mul] using abs_wordLetter_sub_le_wordCellEnvelope M inflow ha
    (show l.val ∈ Icc l.val u.val from ⟨le_rfl, ha.1.trans ha.2⟩) hf hb x

/-- G3.27's additive prior L² error for one shared cell. -/
theorem width_step_le (B : WordBracket d) (M : Model d) (inflow : Bool) (l u : Icc (0:ℝ) 1)
    (hlu : l ≤ u) : (B.step M inflow l u).width M ≤ B.width M +
      2 * ((2:ℝ)^(M.T+1)-1) * Real.sqrt (u.val-l.val) := by
  obtain ⟨hm,hh⟩ := wordCellEnvelope_properties M l u
  have hE : MemLp (wordCellEnvelope M l u) 2 M.prior := .of_bound hm.aestronglyMeasurable _
    (ae_of_all _ fun x => (abs_of_nonneg (hh x).1).trans_le (hh x).2)
  have h := width_expand_le (B.mapOp M (wordLetter inflow l)) M _ hm (fun x => (hh x).1) hE
  have h₁ := B.width_mapOp_le M (wordLetter inflow l)
  have h₂ := lpNorm_wordCellEnvelope_le M l.2.1 (show l.val ≤ u.val from hlu) u.2.2
  change ((B.mapOp M (wordLetter inflow l)).expand _ _ _).width M ≤ _
  linarith [h,h₁,h₂]

end WordBracket

/-- Build one bracket per sequence of cell indices and letter kinds.
The left summand represents a cut and the right summand represents an inflow. -/
def wordBracket {α : Type*} (M : Model d) (l u : α → Icc (0:ℝ) 1)
    (_hlu : ∀ j, l j ≤ u j) (B : WordBracket d) : List (α ⊕ α) → WordBracket d
  | [] => B
  | .inl j :: c => (wordBracket M l u _hlu B c).step M false (l j) (u j)
  | .inr j :: c => (wordBracket M l u _hlu B c).step M true (l j) (u j)

/-- Explicit pointwise containment for every actual physical word encoded on the cells. -/
theorem wordBracket_contains_encodeWord {α : Type*} (M : Model d) (l u : α → Icc (0:ℝ) 1)
    (hlu : ∀ j, l j ≤ u j) (q : Icc (0:ℝ) 1 → α)
    (hcover : ∀ a, a.val ∈ Icc (l (q a)).val (u (q a)).val) (B : WordBracket d)
    {f : Point d → ℝ} (hf : Measurable f) (hB : B.Contains f) (w : List WordOp) :
    (wordBracket M l u hlu B (encodeWord q w)).Contains (wordTest M f w) := by
  induction w with
  | nil => exact hB
  | cons op w ih =>
    have hm := (wordTest_measurable_bound M hf (B.bound_of_contains hB) w).1
    cases op with
    | cut a => exact WordBracket.step_contains _ M false _ _ (hcover a) hm ih
    | inflow a => exact WordBracket.step_contains _ M true _ _ (hcover a) hm ih

/-- A code of length k increases the prior L² width by at most 2 k κ_T √δ. -/
theorem wordBracket_width_le {α : Type*} (M : Model d) (l u : α → Icc (0:ℝ) 1)
    (hlu : ∀ j, l j ≤ u j) (B : WordBracket d) (c : List (α ⊕ α)) {δ : ℝ}
    (_hδ : 0 ≤ δ) (hw : ∀ j, (u j).val - (l j).val ≤ δ) :
    (wordBracket M l u hlu B c).width M ≤ B.width M +
      2 * (c.length : ℝ) * ((2:ℝ)^(M.T+1)-1) * Real.sqrt δ := by
  have hk : 0 ≤ (2:ℝ)^(M.T+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  induction c with
  | nil => simp [wordBracket]
  | cons op c ih =>
    have hstep (b : Bool) (j : α) :
        ((wordBracket M l u hlu B c).step M b (l j) (u j)).width M ≤ B.width M +
          2 * ((c.length : ℝ)+1) * ((2:ℝ)^(M.T+1)-1) * Real.sqrt δ := by
      have hcell := (wordBracket M l u hlu B c).width_step_le M b (l j) (u j) (hlu j)
      have hmono := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hw j))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk)
      linarith
    cases op with
    | inl j => simpa only [wordBracket,List.length_cons,Nat.cast_add_one] using hstep false j
    | inr j => simpa only [wordBracket,List.length_cons,Nat.cast_add_one] using hstep true j

/-- The additive constant from G3.27 obeys the geometric bound in G3.18.
There b = 2^(T/2) and the numerator 2κ is 4(2^T−1)+2. -/
theorem wordBracket_linear_le_geometric (n : ℕ) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 1 < b) :
    2 * (n:ℝ) * κ ≤ (2*κ/(b-1)) * b^n := by
  have hpow := one_add_mul_sub_le_pow (a := b) (by linarith) n
  have hn : (n:ℝ) * (b-1) ≤ b^n := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hb)]
  nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*κ by positivity)]

/-- The G3.18 coefficient itself is bounded by d b^k, where d = 2κ / (b−1). -/
theorem wordBracket_recurrence_le_geometric (k : ℕ) {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 1 < b)
    (D : ℕ → ℝ) (hzero : D 0 = 0) (hrec : ∀ n, D (n+1) = b * D n + 2*κ) :
    D k ≤ (2*κ/(b-1)) * b^k := by
  have hid (n : ℕ) : D n * (b-1) = 2*κ*(b^n-1) := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [hrec,pow_succ]
      linear_combination b * ih
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hb), hid]
  linarith

/-- G3.18's recurrence also bounds the width of each shared-cell bracket.
It applies to arbitrary C/H codes, in particular to H-only codes. -/
theorem wordBracket_width_le_recurrence {α : Type*} (M : Model d) (l u : α → Icc (0:ℝ) 1)
    (hlu : ∀ j, l j ≤ u j) (B : WordBracket d) (c : List (α ⊕ α)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ j, (u j).val - (l j).val ≤ δ) {b : ℝ} (hb : 1 ≤ b)
    (D : ℕ → ℝ) (hzero : D 0 = 0)
    (hrec : ∀ k, D (k+1) = b * D k + 2 * ((2:ℝ)^(M.T+1)-1)) :
    (wordBracket M l u hlu B c).width M ≤ B.width M + D c.length * Real.sqrt δ := by
  let κ := (2:ℝ)^(M.T+1)-1
  have hκ : 0 ≤ κ := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hcoeff (k : ℕ) : 2 * (k:ℝ) * κ ≤ D k := by
    induction k with
    | zero => simp [hzero]
    | succ k ih =>
      have hn : 0 ≤ 2*(k:ℝ)*κ := by positivity
      have hmul : D k ≤ b*D k := le_mul_of_one_le_left (hn.trans ih) hb
      rw [hrec, Nat.cast_add_one]
      change 2 * ((k:ℝ)+1) * κ ≤ b*D k + 2*κ
      linarith
  exact (wordBracket_width_le M l u hlu B c hδ hw).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (hcoeff _) (Real.sqrt_nonneg _)) _)

end NestedSampling
