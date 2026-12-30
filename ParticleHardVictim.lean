module

public import ParticleHardPair
public import ParticleGatePhysical

/-! # The two physical survivors in a three-label cloud

When label zero has uniquely highest rank, every fresh order removes
it. Labels one and two may tie. The first survivor is the available
parent at index zero, and both survivors contribute to the fit before
the parent is sampled. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Hard
open Menu Gate Mix.Covariance

section Victim
variable {E : Type*} {z : E → ℝ} {X : Label 1 → E}
    (h1 : z (X 1) < z (X 0)) (h2 : z (X 2) < z (X 0))

include h1 h2

theorem first_deleted (o : OrderCode 1) : victimRank z X o = 0 := by
  classical
  let σ := decodeOrder 1 o
  let f := fun i => 1 - z (X (σ i))
  let ties := Finset.univ.filter (fun i => f i = Finset.univ.inf' Finset.univ_nonempty f)
  have hne : ties.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he.symm⟩⟩
  have hmin : f (ties.min' hne) = Finset.univ.inf' Finset.univ_nonempty f :=
    (Finset.mem_filter.mp (Finset.min'_mem ties hne)).2
  have hm := hmin.trans_le (Finset.inf'_le f (Finset.mem_univ (σ.symm 0)))
  simp only [f,Equiv.apply_symm_apply,sub_le_sub_iff_left] at hm
  change σ (ties.min' hne) = 0
  generalize σ (ties.min' hne) = i at hm ⊢
  fin_cases i
  · rfl
  · exact (h1.not_ge hm).elim
  · exact (h2.not_ge hm).elim

theorem first_eligible (o : OrderCode 1) : (1 : Label 1) ≠ victimRank z X o := by
  rw [first_deleted h1 h2 o]
  decide

theorem first_parent (o : OrderCode 1) : (victimRank z X o).succAbove 0 = 1 := by
  rw [first_deleted h1 h2 o, Fin.succAbove_zero]
  rfl

end Victim

open CurvedRidge

theorem pair_fit {τ : ℝ} (hτ : 0 < τ) {X : Label 1 → ℝ × ℝ}
    (h1 : RandomRank.scoreRank prior score (X 1) < RandomRank.scoreRank prior score (X 0))
    (h2 : RandomRank.scoreRank prior score (X 2) < RandomRank.scoreRank prior score (X 0))
    (o : OrderCode 1) :
    (physicalBallFit hτ).c 1 0 X o = shape hτ (pair (X 1) (X 2)) := by
  change shape hτ (fun i => physicalMean (RandomRank.scoreRank prior score)
    (features Prod.fst Prod.snd i) X o) = _
  congr 1
  funext i
  unfold physicalMean
  simp only [first_deleted h1 h2 o,Fin.succAbove_zero,Nat.cast_one]
  change (∑ j : Fin 2, features Prod.fst Prod.snd i (X j.succ)) / ((1 : ℝ) + 1) = _
  rw [Fin.sum_univ_two,one_add_one_eq_two]
  rfl

end ParticleReview.Hard
