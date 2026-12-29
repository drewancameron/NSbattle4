module

public import ParticleBatchOrder
import all ParticleBatchOrder

/-! # Strict priority with one permutation for an arbitrary deletion count

The rank of a label counts all labels of larger mass and the tied
labels earlier in the same order. Every rank occurs exactly once,
including when the entire initial cloud is tied. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d) (X : Label n → Point d) (o : OrderCode n)

private theorem trichotomy {a b : Label n} (hne : a ≠ b) :
    Batch.precedes M X o a b ∨ Batch.precedes M X o b a := by
  rcases lt_trichotomy (M.mass (X b)) (M.mass (X a)) with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases lt_or_gt_of_ne ((decodeOrder n o).symm.injective.ne hne) with h'|h'
    · exact Or.inl (Or.inr ⟨h,h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
  · exact Or.inr (Or.inl h)

private theorem trans {a b c : Label n} (hab : Batch.precedes M X o a b)
    (hbc : Batch.precedes M X o b c) : Batch.precedes M X o a c := by
  rcases hab with h|⟨h,ha⟩ <;> rcases hbc with h'|⟨h',hb⟩
  · exact Or.inl (h'.trans h)
  · exact Or.inl (h'.trans_lt h)
  · exact Or.inl (h'.trans_eq h)
  · exact Or.inr ⟨h'.trans h,ha.trans hb⟩

def before (a : Label n) : Finset (Label n) := by
  classical
  exact Finset.univ.filter (fun b => Batch.precedes M X o b a)

private theorem mem_before {a b : Label n} :
    b ∈ before M X o a ↔ Batch.precedes M X o b a := by
  classical
  simp [before]

private theorem notMem_before (a : Label n) : a ∉ before M X o a := by
  simp [mem_before,Batch.precedes]

def priority (a : Label n) : Label n :=
  ⟨(before M X o a).card, by
    have h : before M X o a ⊂ Finset.univ :=
      ⟨Finset.subset_univ _,fun he => notMem_before M X o a (he (Finset.mem_univ _))⟩
    simpa [Label] using Finset.card_lt_card h⟩

private theorem priority_lt {a b : Label n} (h : Batch.precedes M X o a b) :
    priority M X o a < priority M X o b := by
  change (before M X o a).card < (before M X o b).card
  apply Finset.card_lt_card
  exact ⟨fun _ hx => (mem_before M X o).mpr (trans M X o ((mem_before M X o).mp hx) h),
    fun he => notMem_before M X o a (he ((mem_before M X o).mpr h))⟩

theorem priority_injective : Function.Injective (priority M X o) := by
  intro a b he
  by_contra hne
  rcases trichotomy M X o hne with h|h
  · exact (priority_lt M X o h).ne he
  · exact (priority_lt M X o h).ne he.symm

/-- Sort the labels in order of deletion, with ties broken once. -/
def ranking : Equiv.Perm (Label n) :=
  (Equiv.ofBijective (priority M X o)
    (Finite.injective_iff_bijective.mp (priority_injective M X o))).symm

theorem ranking_precedes {i j : Label n} (hij : i < j) :
    Batch.precedes M X o (ranking M X o i) (ranking M X o j) := by
  refine (trichotomy M X o ((ranking M X o).injective.ne hij.ne)).resolve_right ?_
  intro h
  have h' : (ranking M X o).symm (ranking M X o j) <
      (ranking M X o).symm (ranking M X o i) := priority_lt M X o h
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h'
  exact hij.not_gt h'

theorem ranking_zero : ranking M X o 0 = victim M.toSamplerData X o := by
  by_contra h
  have h' : (ranking M X o).symm (victim M.toSamplerData X o) <
      (ranking M X o).symm (ranking M X o 0) :=
    priority_lt M X o (Batch.victim_priority M X o _ h)
  rw [Equiv.symm_apply_apply] at h'
  exact (Fin.not_lt_zero _) h'

private theorem measurable_count (a : Label n) :
    Measurable (fun p : (Label n → Point d) × OrderCode n => (before M p.1 p.2 a).card) := by
  classical
  let A (b : Label n) := {p : (Label n → Point d) × OrderCode n | Batch.precedes M p.1 p.2 b a}
  have hA (b : Label n) : MeasurableSet (A b) := by
    have h (i : Label n) : Measurable (fun p : (Label n → Point d) × OrderCode n => M.mass (p.1 i)) :=
      M.measurable_mass.comp ((measurable_pi_apply i).comp measurable_fst)
    have h' : MeasurableSet {p : (Label n → Point d) × OrderCode n |
        (decodeOrder n p.2).symm b < (decodeOrder n p.2).symm a} :=
      measurable_snd (MeasurableSet.of_discrete
        (s := {o : OrderCode n | (decodeOrder n o).symm b < (decodeOrder n o).symm a}))
    exact (measurableSet_lt (h a) (h b)).union ((measurableSet_eq_fun (h a) (h b)).inter h')
  have he (p : (Label n → Point d) × OrderCode n) :
      (before M p.1 p.2 a).card = ∑ b, if p ∈ A b then (1:ℕ) else 0 := by
    simp [before,A]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun b _ => Measurable.ite (hA b) measurable_const measurable_const

theorem measurable_ranking (i : Label n) :
    Measurable (fun p : (Label n → Point d) × OrderCode n => ranking M p.1 p.2 i) := by
  apply measurable_to_countable'
  intro a
  convert (measurable_count M a) (measurableSet_singleton i.val) using 1
  ext p
  change ranking M p.1 p.2 i = a ↔ (before M p.1 p.2 a).card = i.val
  rw [← Equiv.eq_symm_apply,eq_comm]
  exact Fin.ext_iff

end ParticleReview.Growing
