module

public import ParticleGateDefs
public import ParticleMixFamily
import all ParticleAdaptiveVariation

/-! # A polynomial net for a vector of frozen weights

The schedule depends on a finite vector of weights which is held fixed
through the entire birth. Each strict step is Lipschitz in the vector,
uniformly over the attempt, the cut, the Borel unit ball and the starting
point. Telescoping over the ordered attempts costs the step constant once
per attempt. The coordinatewise lower ends of the equal cells at
resolution j lie within 1/(j+1) of every vector in the maximum distance,
including coordinates of weight one and the empty vector. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Gate
variable {d r : ℕ} {M : Model d}

/-- The coordinatewise lower grid points at resolution j. -/
def gridPoint (j : ℕ) (i : Fin r → Fin (j+1)) : Fin r → Mix.Weight :=
  fun k => wordGridLower j (i k)

/-- The cell containing each coordinate, with the last cell at weight one. -/
def gridCell (j : ℕ) (p : Fin r → Mix.Weight) : Fin r → Fin (j+1) :=
  fun k => wordGridCell j (p k)

theorem grid_dist (j : ℕ) (p : Fin r → Mix.Weight) :
    dist p (gridPoint j (gridCell j p)) ≤ 1 / ((j:ℝ)+1) := by
  refine (dist_pi_le_iff (by positivity)).mpr fun k => ?_
  rw [Subtype.dist_eq,Real.dist_eq]
  exact Mix.grid_error j (p k)

theorem grid_dist_sqrt (j : ℕ) (p : Fin r → Mix.Weight) :
    dist p (gridPoint j (gridCell j p)) ≤ Real.sqrt (1 / ((j:ℝ)+1)) := by
  have hu : 1 / ((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  exact (grid_dist j p).trans
    (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hu))

variable (R : (Fin r → Mix.Weight) → RefreshSchedule M) (hR : ∀ p, (R p).Reversible)
    (B : ℝ) (hB : 0 < B)
    (hs : ∀ p q j a {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → ∀ x,
      |refreshStep M ((R p).kernel j) a f x - refreshStep M ((R q).kernel j) a f x| ≤
        B * dist p q)

include hs in
theorem list_lipschitz (p q : Fin r → Mix.Weight) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (l : List (Fin M.T)) (x : Point d) :
    |refreshProduct M (l.map (R p).kernel) a f x -
      refreshProduct M (l.map (R q).kernel) a f x| ≤ B * l.length * dist p q := by
  induction l generalizing x with
  | nil => simp [refreshProduct]
  | cons j l ih =>
    let F (w : Fin r → Mix.Weight) := refreshProduct M (l.map (R w).kernel) a f
    have hm (w : Fin r → Mix.Weight) : ∀ K ∈ l.map (R w).kernel, IsMarkovKernel K := by
      intro K hK
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hK
      exact (R w).markov i
    have hF (w) : Measurable (F w) := measurable_refreshProduct M _ (hm w) a hf
    have bF (w) : ∀ y, |F w y| ≤ 1 := abs_refreshProduct_le M _ (hm w) a hb
    let := (R p).markov j
    rw [List.length_cons,Nat.cast_succ]
    change |refreshStep M ((R p).kernel j) a (F p) x -
      refreshStep M ((R q).kernel j) a (F q) x| ≤ _
    refine (abs_sub_le _ (refreshStep M ((R p).kernel j) a (F q) x) _).trans ?_
    have ht := step_test_contraction M ((R p).kernel j) a (hF p) (hF q) (bF p) (bF q) ih x
    have hd := hs p q j a (hF q) (bF q) x
    exact (add_le_add ht hd).trans_eq (by ring)

include hs in
/-- The full product estimate applies simultaneously to the Borel unit ball. -/
theorem product_lipschitz (p q : Fin r → Mix.Weight) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshProduct M (R p).moves a f x - refreshProduct M (R q).moves a f x| ≤
      B * M.T * dist p q := by
  simpa only [RefreshSchedule.moves,List.ofFn_eq_map,List.length_finRange] using
    list_lipschitz R B hs p q a hf hb (List.finRange M.T) x

def family : WalkFamily M (Fin r → Mix.Weight) where
  schedule := R
  reversible := hR
  rank := r
  K := B * M.T
  K_nonneg := mul_nonneg hB.le (Nat.cast_nonneg _)
  net j i := gridPoint j i
  approx := by
    intro j p
    refine ⟨gridCell j p,fun a f hf hb x => ?_⟩
    exact (product_lipschitz R B hs p _ a hf hb x).trans
      (mul_le_mul_of_nonneg_left (grid_dist_sqrt j p) (mul_nonneg hB.le (Nat.cast_nonneg _)))

@[simp] theorem family_schedule : (family R hR B hB hs).schedule = R := rfl

@[simp] theorem family_rank : (family R hR B hB hs).rank = r := rfl

@[simp] theorem family_K : (family R hR B hB hs).K = B * M.T := rfl

@[simp] theorem family_net (j : ℕ) (i : Fin r → Fin (j+1)) :
    (family R hR B hB hs).net j i = gridPoint j i := rfl

theorem family_close (p q : Fin r → Mix.Weight) {ε : ℝ} (h : B * M.T * dist p q < ε) :
    (family R hR B hB hs).Close p q ε :=
  ⟨_,h,fun a _ hf hb x => product_lipschitz R B hs p q a hf hb x⟩

end ParticleReview.Gate
