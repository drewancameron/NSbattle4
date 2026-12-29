module

public import RefreshWordBrackets
import all RefreshApproximation

/-! # Countable determining words with independently chosen walks

In the G3.20 and G3.37 approximation each inflow keeps one strict mass for
its outer cut and every attempt. The additional walk parameter has a finite
net at each resolution, uniform over bounded Borel tests and physical seeds.
The determining words retain all ties, including at the endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d m k : ℕ}

/-- A net for the entire walk at resolution j, uniform over the mass and the
Borel unit ball. No regularity of the leaf or the parameter selector is needed. -/
structure WalkFamily (M : Model d) (P : Type) where
  schedule : P → RefreshSchedule M
  reversible : ∀ p, (schedule p).Reversible
  rank : ℕ
  K : ℝ
  K_nonneg : 0 ≤ K
  net : ∀ j : ℕ, (Fin rank → Fin (j+1)) → P
  approx : ∀ j p, ∃ i, ∀ (a : ℝ) (f : Point d → ℝ), Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ x, |refreshProduct M (schedule p).moves a f x -
      refreshProduct M (schedule (net j i)).moves a f x| ≤ K * Real.sqrt (1/((j:ℝ)+1))

abbrev WalkOrbitIndex (P : Type) (m k : ℕ) := Fin m × {w : List (P × WordOp) // w.length ≤ k}

abbrev WalkGridIndex (r m k : ℕ) :=
  Fin m × {w : List ((Σ j : ℕ, Fin r → Fin (j+1)) × RationalWordOp) // w.length ≤ k}

instance (P : Type) (m k : ℕ) [NeZero m] : Nonempty (WalkOrbitIndex P m k) :=
  ⟨0,[],Nat.zero_le _⟩

instance (r m k : ℕ) [NeZero m] : Nonempty (WalkGridIndex r m k) :=
  ⟨0,[],Nat.zero_le _⟩

namespace WalkFamily

variable {M : Model d} {P : Type} (W : WalkFamily M P)

/-- Different letters may use different schedules. A cut ignores its schedule. -/
def wordTest (f : Point d → ℝ) : List (P × WordOp) → Point d → ℝ
  | [] => f
  | (p, op) :: w => refreshWordTest M (W.schedule p).moves (wordTest f w) [op]

theorem wordTest_properties {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (w : List (P × WordOp)) :
    Measurable (W.wordTest f w) ∧ ∀ x, |W.wordTest f w x| ≤ B := by
  induction w with
  | nil => exact ⟨hf,hb⟩
  | cons op w ih =>
    exact refreshWordTest_measurable_bound M _ (W.schedule op.1).markov_moves ih.1 ih.2 [op.2]

def wordOrbitTest (F : Fin m → Point d → ℝ) {k : ℕ}
    (z : WalkOrbitIndex P m k) : Point d → ℝ :=
  W.wordTest (F z.1) z.2.val

theorem wordOrbitTest_properties {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (z : WalkOrbitIndex P m k) :
    Measurable (W.wordOrbitTest F z) ∧ ∀ x, |W.wordOrbitTest F z x| ≤ 1 :=
  W.wordTest_properties (hF _) (hb _) _

def center (j : ℕ) (p : P) : P := W.net j (W.approx j p).choose

theorem center_bound (j : ℕ) (p : P) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshProduct M (W.schedule p).moves a f x -
      refreshProduct M (W.schedule (W.center j p)).moves a f x| ≤ W.K * Real.sqrt (1/((j:ℝ)+1)) :=
  (W.approx j p).choose_spec a f hf hb x

def decodeLetter (q : (Σ j : ℕ, Fin W.rank → Fin (j+1)) × RationalWordOp) : P × WordOp :=
  (W.net q.1.1 q.1.2, RationalWordOp.toWordOp q.2)

def decode (q : WalkGridIndex W.rank m k) : WalkOrbitIndex P m k :=
  ⟨q.1,q.2.val.map W.decodeLetter,by simpa using q.2.property⟩

private def encodeLetter (j : ℕ) :
    P × WordOp → (Σ j : ℕ, Fin W.rank → Fin (j+1)) × RationalWordOp
  | (p, .cut a) => (⟨j,(W.approx j p).choose⟩, .inl (rationalWordMass a j))
  | (p, .inflow a) => (⟨j,(W.approx j p).choose⟩, .inr (rationalWordMass a j))

/-- The walk may change as the mass approaches from below. The net error
bounds the change of schedule before taking the fixed-schedule limit. -/
theorem tendsto_product_center (p : P) {a : ℕ → ℝ} {v : ℝ} (ha : ∀ j, a j ≤ v)
    (ht : Tendsto a atTop (𝓝 v)) {g : ℕ → Point d → ℝ} {f : Point d → ℝ}
    (hm : ∀ j, Measurable (g j)) (hb : ∀ j x, |g j x| ≤ 1)
    (hg : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x))) (x : Point d) :
    Tendsto (fun j => refreshProduct M (W.schedule (W.center j p)).moves (a j) (g j) x)
      atTop (𝓝 (refreshProduct M (W.schedule p).moves v f x)) := by
  have h := tendsto_refreshProduct_from_below M _ (W.schedule p).markov_moves ha ht hm hb hg x
  have he : Tendsto (fun j : ℕ => W.K * Real.sqrt (1 / ((j:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.const_mul W.K
  have hd : Tendsto (fun j => refreshProduct M (W.schedule p).moves (a j) (g j) x -
      refreshProduct M (W.schedule (W.center j p)).moves (a j) (g j) x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [neg_zero] using he.neg) he ?_ ?_
    · exact fun j => (abs_le.mp (W.center_bound j p _ (hm j) (hb j) x)).1
    · exact fun j => (abs_le.mp (W.center_bound j p _ (hm j) (hb j) x)).2
  simpa only [sub_sub_cancel,sub_zero] using h.sub hd

private theorem tendsto_wordTest {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (w : List (P × WordOp)) (x : Point d) :
    Tendsto (fun j => W.wordTest f ((w.map (W.encodeLetter j)).map W.decodeLetter) x)
      atTop (𝓝 (W.wordTest f w x)) := by
  induction w generalizing x with
  | nil => exact tendsto_const_nhds
  | cons op w ih =>
    have hw j := W.wordTest_properties hf hb ((w.map (W.encodeLetter j)).map W.decodeLetter)
    obtain ⟨p,op⟩ := op
    cases op with
    | cut a =>
      obtain ⟨_,ha,ht⟩ := rationalWordMass_from_below a
      exact RefreshSchedule.tendsto_cutTest_from_below (M := M) ha ht x (ih x)
    | inflow a =>
      obtain ⟨_,ha,ht⟩ := rationalWordMass_from_below a
      exact RefreshSchedule.tendsto_cutTest_from_below (M := M) ha ht x
        (W.tendsto_product_center p ha ht (fun j => (hw j).1) (fun j => (hw j).2) ih x)

/-- A countable family suffices for any finite list of bounded Borel leaves.
The same sequence works at every seed, even at a strict boundary. -/
theorem pointwise_approx {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (z : WalkOrbitIndex P m k) :
    ∃ u : ℕ → WalkGridIndex W.rank m k, ∀ x,
      Tendsto (fun j => W.wordOrbitTest F (W.decode (u j)) x) atTop (𝓝 (W.wordOrbitTest F z x)) := by
  refine ⟨fun j => ⟨z.1,z.2.val.map (W.encodeLetter j),by simpa using z.2.property⟩, ?_⟩
  exact W.tendsto_wordTest (hF _) (hb _) z.2.val

end WalkFamily
end ParticleReview
