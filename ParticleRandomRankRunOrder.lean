module

public import ParticleRandomRankRunPatch
import all ParticleConullWalk

/-! # Running selection and strict acceptance with another comparator

Write R x y when y is strictly preferred to x. Agreement on every pair
in one set of full measure suffices for equality of the trajectories.
This permits repeated states and singular transitions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview

namespace RandomRank
open Conull.Presentation
variable {d n : ℕ} {E : Type*} {B : Set E}

def priority (σ : Equiv.Perm (Label n)) (s : Finset (Label n)) : Label n :=
  if h : s.Nonempty then σ (s.min' h) else σ 0

open Classical in
/-- Choose the earliest least-preferred label in priority order. If the
relation has no minimum, fall back to the first label in priority order. -/
def orderedVictim (R : E → E → Prop) (X : Label n → E) (o : OrderCode n) : Label n :=
  let σ := decodeOrder n o
  priority σ (Finset.univ.filter (fun i => ∀ j, ¬ R (X (σ j)) (X (σ i))))

theorem AllIn.fold_congr {a b : E → Prop} (he : ∀ y ∈ B, a y ↔ b y)
    {l : List (E → E)} {x : E} (h : AllIn B l x) :
    l.foldl (choose a) x = l.foldl (choose b) x := by
  induction l generalizing x with
  | nil => rfl
  | cons f l ih =>
    by_cases hy : b (f x) <;>
      simp only [List.foldl_cons, choose, he _ (AllIn.seed h.2), hy, ↓reduceIte]
    · exact ih h.2
    · exact ih h.1

variable (M : Model d) (D : Fin M.T → E → Point d × ℝ → E) (R : E → E → Prop)

/-- A failed strict comparison retains the entire current point. -/
def orderedBirth (X : Label n → E) (e : EventNoise M.toSamplerData n) (i : Label n) : E :=
  (proposals D id e.2.2).foldl (choose (R (X i))) (X (i.succAbove e.2.1))

def orderedLive (n : ℕ) (ζ : TargetNoise M E n) : ℕ → Label n → E
  | 0 => ζ.1
  | k+1 =>
    let X := orderedLive n ζ k
    let e := ζ.2 k
    let i := orderedVictim R X e.1
    Function.update X i (orderedBirth M D R X e i)

def orderedSequence (n : ℕ) (ζ : TargetNoise M E n) : RankPresentation.Sequence E n :=
  fun k => (orderedLive M D R n ζ k, (ζ.2 k).1, (ζ.2 k).2.1)

end RandomRank

open RandomRank
namespace Conull.Presentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : Presentation S E) {D : Fin M.T → E → Point d × ℝ → E}
  {π : Measure E} {z : E → ℝ} {K : Fin M.T → Kernel E E} {B : Set E} {R : E → E → Prop}

/-- All tied minimizing labels are preserved, including their order. -/
theorem orderedVictim_eq (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ P.rank y < P.rank x)
    (X : Label n → E) (hX : ∀ j, X j ∈ B) (o : OrderCode n) :
    orderedVictim R X o = P.victim X o := by
  classical
  let σ := decodeOrder n o
  let f := fun i => P.likelihood (X (σ i))
  let ties := Finset.univ.filter (fun i => f i = Finset.univ.inf' Finset.univ_nonempty f)
  have hne : ties.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  have he : Finset.univ.filter (fun i => ∀ j, ¬ R (X (σ j)) (X (σ i))) = ties := by
    ext i
    simp only [ties, Finset.mem_filter, at_min_iff]
    apply and_congr_right'
    apply forall_congr'
    intro j
    rw [hR _ (hX _) _ (hX _), not_lt]
    simp only [f, likelihood, sub_le_sub_iff_left]
  change RandomRank.priority σ _ = σ (ties.min' hne)
  rw [he, RandomRank.priority, dite_eq_left hne]

theorem orderedBirth_eq (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ P.rank y < P.rank x)
    (X : Label n → E) (e : EventNoise M.toSamplerData n) (i : Label n)
    (hx : X i ∈ B) (hc : AllIn B (proposals D id e.2.2) (X (i.succAbove e.2.1))) :
    orderedBirth M D R X e i = P.simEventBirth D X e i := by
  let w : Fin M.T → Point d × ℝ := e.2.2
  let j := i.succAbove e.2.1
  change (proposals D id w).foldl (choose (R (X i))) (X j) =
    P.simWalk D (P.likelihood (X i)) (X j) w
  rw [P.simWalk_fold D]
  refine AllIn.fold_congr (fun y hy => ?_) hc
  simp only [likelihood, sub_lt_sub_iff_left, hR _ hx y hy]

/-- The same initial cloud, priority codes, survivor codes and primitive
draws give the same sequence using the alternative comparator. -/
theorem simSequence_ordered (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (R : E → E → Prop)
    (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ z y < z x) (n : ℕ) :
    P.simSequence D n =ᵐ[P.targetLaw n] orderedSequence M D R n := by
  filter_upwards [P.simRun_in_ae h hinv hD hl hB n] with ζ hg
  have hr : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ P.rank y < P.rank x := by
    rw [h.2.1]
    exact hR
  have hlive (k : ℕ) : orderedLive M D R n ζ k = P.simLive D n ζ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [orderedLive, simLive, ih, P.orderedVictim_eq hr _ (fun j => (hg k j).1)]
      exact congrArg (Function.update _ _)
        (P.orderedBirth_eq hr _ _ _ (hg k _).1 (hg k _).2)
  funext k
  simp only [simSequence, orderedSequence, hlive]

/-- In particular the alternate implementation has the same law as the
reference sequence of the presentation. -/
theorem orderedSequence_law_eq (h : P.Realizes π z K) (hinv : ∀ i, (K i).Invariant π)
    (hD : ∀ i, Measurable (Function.uncurry (D i)))
    (hl : ∀ i, ∀ᵐ y ∂π, (M.toSamplerData.proposal.prod unitDraw).map (D i y) = K i y)
    (hB : ∀ᵐ x ∂π, x ∈ B) (R : E → E → Prop)
    (hR : ∀ x ∈ B, ∀ y ∈ B, R x y ↔ z y < z x) (n : ℕ) :
    (P.targetLaw n).map (orderedSequence M D R n) =
      (P.targetLaw n).map (P.simSequence P.draw n) :=
  (Measure.map_congr (P.simSequence_ordered h hinv hD hl hB R hR n).symm).trans
    (P.simSequence_law_eq_ae h hinv hD hl n)

end Conull.Presentation
end ParticleReview
