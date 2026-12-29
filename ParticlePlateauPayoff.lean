module

public import ParticlePlateauBase

/-! # State payoffs and signed jumps at internal bin edges

Only the first coordinate enters the state payoff. It may have either sign.
For `m + 1` states the expansion has `m` possible jumps, including the
empty sum for one state. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Plateau.Weights
variable {m : ℕ}

theorem measurable_payoff (g : Fin m → ℝ) :
    Measurable (fun x : Fin m × U => g x.1) :=
  (measurable_of_finite g).comp measurable_fst

theorem bounded_payoff (g : Fin m → ℝ) :
    ∃ C : ℝ, ∀ x : Fin m × U, |g x.1| ≤ C :=
  ⟨∑ i, |g i|, fun x =>
    Finset.single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x.1)⟩

theorem integral_payoff (w : Weights m) (g : Fin m → ℝ) :
    (∫ x, g x.1 ∂w.prior) = ∑ i, w.p i * g i := by
  have hp : MeasurePreserving Prod.fst w.prior w.stateLaw := measurePreserving_fst
  have hi : Integrable g w.stateLaw := .of_finite
  rw [← integral_map hp.measurable.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    hp.map_eq]
  unfold stateLaw at hi ⊢
  rw [integral_sum_measure hi, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (w.pos i).le, smul_eq_mul]

/-- Signed drop at the left edge of the bin numbered `j.succ`. -/
def jump (g : Fin (m+1) → ℝ) (j : Fin m) : ℝ := g j.castSucc - g j.succ

theorem jump_nonneg {g : Fin (m+1) → ℝ} (hg : Antitone g) (j : Fin m) :
    0 ≤ jump g j :=
  sub_nonneg.mpr (hg Fin.castSucc_lt_succ.le)

theorem jump_eq_zero_iff (g : Fin (m+1) → ℝ) (j : Fin m) :
    jump g j = 0 ↔ g j.castSucc = g j.succ :=
  sub_eq_zero

theorem payoff_by_state (g : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    g i = g (Fin.last m) + ∑ j : Fin m, jump g j * (if i < j.succ then 1 else 0) := by
  induction i using Fin.reverseInduction with
  | last => simp [not_lt.mpr (Fin.le_last _)]
  | cast i ih =>
    have step (j : Fin m) :
        jump g j * (if i.castSucc < j.succ then 1 else 0) =
          (if i = j then jump g j else 0) +
            jump g j * (if i.succ < j.succ then 1 else 0) := by
      simp only [Fin.castSucc_lt_succ_iff, Fin.succ_lt_succ_iff]
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.le, h.ne]
      · simp [h]
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [step]
    rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, add_left_comm, ← ih, jump,
      sub_add_cancel]

/-- The prior expectation has the same expansion with each strict indicator
replaced by the cumulative mass to the left of its edge. -/
theorem payoff_centre (w : Weights (m+1)) (g : Fin (m+1) → ℝ) :
    ∑ i, w.p i * g i =
      g (Fin.last m) + ∑ j : Fin m, jump g j * w.left j.succ := by
  calc
    _ = ∑ i, (w.p i * g (Fin.last m) +
        ∑ j : Fin m, jump g j * (if i < j.succ then w.p i else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [payoff_by_state g i, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by split <;> simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, w.total, one_mul, Finset.sum_comm]
      simp only [← Finset.mul_sum, left, Finset.sum_filter]

end ParticleReview.Plateau.Weights
