module

public import ParticlePlateauRank
public import ParticlePlateauPayoffTotal

/-! # Strict rank updates with a persistent coordinate

A rejected attempt retains the *pair*. Repeated rejections therefore
create a duplicate of the seed, including its position inside its bin. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d n : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U))

theorem victim_max_rank (hL : P.likelihood = w.comparison) (X : Label n → Fin m × U)
    (o : OrderCode n) (i : Label n) :
    w.rank (X i) ≤ w.rank (X (P.victim X o)) := by
  have hv := P.victim_min X o i
  rw [hL, comparison, comparison, sub_le_sub_iff_left] at hv
  exact hv

/-- The strict test applies to the proposed pair, even in the seed's bin. -/
theorem step_rank (hL : P.likelihood = w.comparison)
    (i : Fin M.T) (z x : Fin m × U) (e : Point d × ℝ) :
    P.step i (P.likelihood z) x e =
      if w.rank (P.draw i x e) < w.rank z then P.draw i x e else x := by
  simp only [RankPresentation.step, hL, comparison, sub_lt_sub_iff_left]

theorem walk_rejected (hL : P.likelihood = w.comparison)
    (z x : Fin m × U) (e : Fin M.T → Point d × ℝ)
    (hrej : ∀ i, w.rank z ≤ w.rank (P.draw i x (e i))) :
    P.walk (P.likelihood z) x e = x := by
  unfold RankPresentation.walk
  induction List.finRange M.T with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, w.step_rank P hL, ite_eq_right (hrej i).not_gt, ih]

/-- The seed is a surviving label, including when it ties the victim.
The newborn copies the seed exactly on a fully rejected event. -/
theorem birth_rejected (hL : P.likelihood = w.comparison)
    (X : Label n → Fin m × U) (e : EventNoise M.toSamplerData n)
    (hrej : ∀ i, w.rank (X (P.victim X e.1)) ≤
      w.rank (P.draw i (X ((P.victim X e.1).succAbove e.2.1)) (e.2.2 i))) :
    P.eventBirth X e (P.victim X e.1) = X ((P.victim X e.1).succAbove e.2.1) :=
  w.walk_rejected P hL _ _ _ hrej

theorem same_state_rank (i : Fin m) (u v : U) :
    w.rank (i,u) < w.rank (i,v) ↔ u.val < v.val := by
  simp only [rank, add_lt_add_iff_left, mul_lt_mul_iff_right₀ (w.pos i)]

end ParticleReview.Plateau.Weights
