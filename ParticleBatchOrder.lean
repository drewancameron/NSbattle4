module

public import ParticleBatchSelection
import Mathlib.Order.Fin.Basic

/-! # Deletion priority for tied ranks

Both comparisons refer to the inverse of the original permutation, which
gives each label's position in the common tie-breaking order. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Batch
variable {d n : ℕ} (M : Model d)

/-- Decreasing mass, then increasing position in the order. -/
def precedes (X : Label n → Point d) (o : OrderCode n) (a b : Label n) : Prop :=
  M.mass (X b) < M.mass (X a) ∨
    (M.mass (X b) = M.mass (X a) ∧
      (decodeOrder n o).symm a < (decodeOrder n o).symm b)

private theorem victim_priority (X : Label n → Point d) (o : OrderCode n) (i : Label n)
    (hi : i ≠ victim M.toSamplerData X o) :
    precedes M X o (victim M.toSamplerData X o) i := by
  classical
  rcases (RefreshSchedule.mass_le_victim (M := M) X o i).lt_or_eq with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,lt_of_le_of_ne ?_ ((decodeOrder n o).symm.injective.ne hi.symm)⟩
  let σ := decodeOrder n o
  let f := fun j => M.likelihood (X (σ j))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun j => f j = a)
  have ht : ties.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  have he : M.likelihood (X i) = M.likelihood (X (victim M.toSamplerData X o)) := by
    apply le_antisymm
    · exact le_of_not_gt (fun hlt => h.not_lt ((M.likelihood_lt_iff_mass_lt _ _).mp hlt))
    · exact ProofPlan.victim_min M.toSamplerData X o i
  change σ.symm (σ (ties.min' ht)) ≤ σ.symm i
  rw [σ.symm_apply_apply]
  apply Finset.min'_le
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  change M.likelihood (X (σ (σ.symm i))) = a
  rw [σ.apply_symm_apply,he]
  exact (Finset.mem_filter.mp (ties.min'_mem ht)).2

variable (X : Label (n+1) → Point d) (o : OrderCode (n+1))

/-- The first victim precedes every other label and the second precedes
every surviving label. This includes ties spanning both deleted ranks. -/
theorem top_two :
    (∀ i, i ≠ first M X o → precedes M X o (first M X o) i) ∧
    (∀ i, i ≠ first M X o → i ≠ second M X o → precedes M X o (second M X o) i) := by
  refine ⟨victim_priority M X o,?_⟩
  intro i h₁ h₂
  obtain ⟨j,rfl⟩ := (mem_range_survivor M X o i).mpr ⟨h₁,h₂⟩
  have h := victim_priority M (reduced M X o) (orderId n)
    ((index M X o).succAbove j) (Fin.succAbove_ne _ _)
  rcases h with h|⟨he,h⟩
  · exact Or.inl h
  refine Or.inr ⟨he,?_⟩
  rw [decode_orderId] at h
  simp only [second,survivor,remaining,Equiv.symm_apply_apply]
  exact Fin.strictMono_succAbove _ h

end ParticleReview.Batch
