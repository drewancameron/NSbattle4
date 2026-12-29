module

public import ParticleAdaptiveBrackets
public import ParticleAdaptiveMesh
public import WordDifferenceSource

/-! # A common strict cut with two nearby walks

For target A step 4, only the walk of the terminal inflow changes. The
other letters form an arbitrary common prefix. A strict operator radius
controls the pointwise difference even at a tied seed. Thus the drift
bound can use a small uniform envelope throughout the prefix recursion.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview.WalkFamily
variable {d m k : ℕ} {M : Model d} {P : Type} (W : WalkFamily M P) {ε : ℝ}

def Close (p q : P) (ε : ℝ) : Prop :=
  ∃ b < ε, ∀ a (f : Point d → ℝ), Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
    |refreshProduct M (W.schedule p).moves a f x -
      refreshProduct M (W.schedule q).moves a f x| ≤ b

theorem close_refl (p : P) (hε : 0 < ε) : W.Close p p ε :=
  ⟨0,hε,fun _ _ _ _ _ => by simp⟩

/-- A single constant converts spectral-interval matrix distances into
the strict operator radius, independently of mass, seed and leaf. -/
theorem gaussian_close (M : Model d) {l C : ℝ} (hl : 0 < l) (hlC : l ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ p q : covarianceInterval d l C, ∀ ε : ℝ,
      K * ‖p.val - q.val‖ < ε → (gaussianWalkFamily M hl hlC).Close p q ε := by
  obtain ⟨K,hK,h⟩ := gaussianProduct_lipschitz M hl hlC
  exact ⟨K,hK,fun p q _ he => ⟨_,he,h _ p.property _ q.property⟩⟩

structure PairIndex (m k : ℕ) (ε : ℝ) where
  leaf : Fin m
  left : P
  right : P
  mass : Icc (0:ℝ) 1
  near : W.Close left right ε
  «prefix» : List (P × WordOp)
  hp : «prefix».length ≤ k

theorem pairIndex_nonempty [NeZero m] (k : ℕ) (hε : 0 < ε) : Nonempty (W.PairIndex m k ε) := by
  let p := W.net 0 (fun _ => 0)
  exact ⟨0,p,p,⟨0,le_rfl,zero_le_one⟩,W.close_refl p hε,[],Nat.zero_le _⟩

def PairIndex.prepend {W : WalkFamily M P} (z : W.PairIndex m k ε)
    (p : P) (a : Icc (0:ℝ) 1) : W.PairIndex m (k+1) ε :=
  ⟨z.leaf,z.left,z.right,z.mass,z.near,(p,.inflow a) :: z.prefix,Nat.succ_le_succ z.hp⟩

def PairIndex.member {W : WalkFamily M P} (z : W.PairIndex m k ε) (p : P) :
    WalkOrbitIndex P m (k+1) :=
  ⟨z.leaf,z.prefix ++ [(p,.inflow z.mass)], by simpa using z.hp⟩

def pairTest (F : Fin m → Point d → ℝ) (z : W.PairIndex m k ε) : Point d → ℝ :=
  fun x => W.wordOrbitTest F (z.member z.left) x - W.wordOrbitTest F (z.member z.right) x

variable {F : Fin m → Point d → ℝ}

theorem pairTest_prepend (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (z : W.PairIndex m k ε) (p : P) (a : Icc (0:ℝ) 1) :
    W.pairTest F (z.prepend p a) =
      cutTest M a (refreshProduct M (W.schedule p).moves a (W.pairTest F z)) := by
  have hl := W.wordOrbitTest_properties hf hb (z.member z.left)
  have hr := W.wordOrbitTest_properties hf hb (z.member z.right)
  exact ((W.schedule p).wordOp_sub (.inflow a) hl.1 hr.1 hl.2 hr.2).symm

/-- Each common prefix preserves the small envelope, however long it is. -/
theorem pairTest_properties (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (z : W.PairIndex m k ε) :
    Measurable (W.pairTest F z) ∧ ∀ x, |W.pairTest F z x| ≤ ε := by
  have hm (w : List (P × WordOp)) (p : P) :=
    W.wordTest_properties (hf z.leaf) (hb _) (w ++ [(p,.inflow z.mass)])
  refine ⟨(hm z.prefix z.left).1.sub (hm z.prefix z.right).1, ?_⟩
  let test (w : List (P × WordOp)) (p : P) := W.wordTest (F z.leaf) (w ++ [(p,.inflow z.mass)])
  change ∀ x, |test z.prefix z.left x - test z.prefix z.right x| ≤ ε
  induction z.prefix with
  | nil =>
    obtain ⟨b,hb',h⟩ := z.near
    intro x
    have hg := h z.mass (F z.leaf) (hf _) (hb _) x
    by_cases hc : M.mass x < z.mass
    · simpa [test,wordTest,refreshWordTest,cutTest,hc] using hg.trans hb'.le
    · simpa [test,wordTest,refreshWordTest,cutTest,hc] using
        (abs_nonneg _).trans (hg.trans hb'.le)
  | cons op w ih =>
    have hl := hm w z.left
    have hr := hm w z.right
    have h := refreshWordTest_measurable_bound M _ (W.schedule op.1).markov_moves
      (f := fun x => test w z.left x - test w z.right x) (hl.1.sub hr.1) ih [op.2]
    rw [(W.schedule op.1).wordOp_sub op.2 hl.1 hr.1 hl.2 hr.2] at h
    exact h.2

abbrev PairTemplate (m k ℓ : ℕ) :=
  W.Template m (k+1) (wordDyadicRadius ℓ) × W.Template m (k+1) (wordDyadicRadius ℓ)

/-- Pair opposite endpoints as in G4.30. Half differences have unit
envelope and retain the dyadic radius. -/
def pairBrackets (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ)
    (hf : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1) :
    SourceBrackets M (fun z : W.PairIndex m k ε => fun x => W.pairTest F z x / 2)
      (W.PairTemplate m k) := by
  let A := W.fullWordSourceBrackets F (k+1) hf hb
  refine ⟨fun ℓ b => (A.bracket ℓ b.1).halfSub (A.bracket ℓ b.2),
    fun ℓ z => (A.select ℓ (z.member z.left), A.select ℓ (z.member z.right)), ?_, ?_⟩
  · intro ℓ z x
    obtain ⟨hl,hu⟩ := A.covers ℓ (z.member z.left) x
    obtain ⟨hl',hu'⟩ := A.covers ℓ (z.member z.right) x
    exact ⟨div_le_div_of_nonneg_right (sub_le_sub hl hu') (by norm_num),
      div_le_div_of_nonneg_right (sub_le_sub hu hl') (by norm_num)⟩
  · intro ℓ b
    exact (WordBracket.halfSub_width M _ _).trans (by
      linarith only [A.width_le ℓ b.1,A.width_le ℓ b.2])

theorem pairTemplate_log_card (m k ℓ : ℕ) [NeZero m] :
    Real.log (Fintype.card (W.PairTemplate m k ℓ)) ≤
      8 * W.entropyConstant m * ((k:ℝ)+1)^2 * (ℓ+1) := by
  have h := W.wordTemplate_log_card m (k+1) ℓ (Nat.pos_of_ne_zero (NeZero.ne m))
  unfold PairTemplate
  rw [Fintype.card_prod,Nat.cast_mul,← sq,Real.log_pow,Nat.cast_ofNat]
  push_cast at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hl : 0 ≤ W.entropyConstant m := zero_le_one.trans (W.one_le_entropyConstant m)
  have hle : (k:ℝ)+1+1 ≤ 2*((k:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine le_trans (b := 2*(W.entropyConstant m * (2*((k:ℝ)+1))^2 * (ℓ+1))) ?_ (by exact le_of_eq (by ring))
  gcongr

end ParticleReview.WalkFamily
