module

public import ParticlePlateauBins
public import ParticlePlateauPayoff

/-! # Strict rank cuts representing the finite state payoff -/

@[expose] public section
noncomputable section
open Set NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m : ℕ} (w : Weights (m+1))

theorem edge_mem (j : Fin m) : w.left j.succ ∈ Ioo (0 : ℝ) 1 :=
  ⟨(add_pos_of_nonneg_of_pos (w.left_nonneg _) (w.pos _)).trans_le
      (w.right_le_left (Fin.castSucc_lt_succ (i := j))),
    (lt_add_of_pos_right _ (w.pos _)).trans_le (w.right_le_one _)⟩

/-- Time of the strict cut just before entering bin `j.succ`. -/
def edgeTime (j : Fin m) : ℝ := -Real.log (w.left j.succ)

theorem edgeTime_pos (j : Fin m) : 0 < w.edgeTime j :=
  neg_pos.mpr (Real.log_neg (w.edge_mem j).1 (w.edge_mem j).2)

theorem r_edgeTime (j : Fin m) : r (w.edgeTime j) = w.left j.succ := by
  rw [r, edgeTime, neg_neg, Real.exp_log (w.edge_mem j).1]

/-- At an exact edge the point belongs to the bin on its right, so that
edge's indicator is zero. Zero coefficients remove ties in the payoff. -/
theorem payoff_decomposition (g : Fin (m+1) → ℝ) (x : Fin (m+1) × U) :
    g x.1 = g (Fin.last m) +
      ∑ j : Fin m, jump g j * (if w.rank x < w.left j.succ then 1 else 0) := by
  simp only [w.rank_lt_left_iff]
  exact payoff_by_state g x.1

end ParticleReview.Plateau.Weights
