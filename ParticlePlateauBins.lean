module

public import ParticlePlateauBase

/-! # Half-open bins for finite states

The comparison uses the whole rank. In particular, a lower endpoint belongs
to the new state, even if its payoff agrees with that of the preceding state. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Plateau.Weights

variable {m : ℕ} (w : Weights m)

theorem left_nonneg (i : Fin m) : 0 ≤ w.left i :=
  Finset.sum_nonneg fun j _ => (w.pos j).le

theorem right_eq (i : Fin m) :
    w.left i + w.p i = ∑ j ∈ Finset.univ.filter (· ≤ i), w.p j := by
  have he : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [he, Finset.sum_insert (by simp), add_comm, left]

theorem right_le_one (i : Fin m) : w.left i + w.p i ≤ 1 := by
  rw [w.right_eq, ← w.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => (w.pos j).le)

theorem right_le_left {i j : Fin m} (h : i < j) : w.left i + w.p i ≤ w.left j := by
  rw [w.right_eq, left]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => (w.pos k).le)
  intro k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hk).2).trans_lt h⟩

theorem rank_bin (x : Fin m × U) :
    w.rank x ∈ Ico (w.left x.1) (w.left x.1 + w.p x.1) := by
  exact ⟨le_add_of_nonneg_right (mul_nonneg (w.pos _).le x.2.property.1),
    add_lt_add_right (mul_lt_of_lt_one_right (w.pos _) x.2.property.2) _⟩

theorem rank_mem (x : Fin m × U) : w.rank x ∈ Ico (0 : ℝ) 1 :=
  ⟨(w.left_nonneg _).trans (w.rank_bin x).1, (w.rank_bin x).2.trans_le (w.right_le_one _)⟩

theorem rank_lt_left_iff (x : Fin m × U) (i : Fin m) : w.rank x < w.left i ↔ x.1 < i := by
  refine ⟨fun h => ?_, fun h => (w.rank_bin x).2.trans_le (w.right_le_left h)⟩
  rcases lt_trichotomy x.1 i with hi|hi|hi
  · exact hi
  · exact False.elim (h.not_ge (hi ▸ (w.rank_bin x).1))
  · exact False.elim (h.not_ge ((le_add_of_nonneg_right (w.pos i).le).trans
      ((w.right_le_left hi).trans (w.rank_bin x).1)))

theorem measurable_rank : Measurable w.rank :=
  ((measurable_of_finite w.left).comp measurable_fst).add
    (((measurable_of_finite w.p).comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd))

theorem rank_injective : Function.Injective w.rank := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hij : i = j := by
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · have hlt := (w.rank_lt_left_iff (i,u) j).mpr h
      rw [he] at hlt
      exact hlt.not_ge (w.rank_bin (j,v)).1
    · have hlt := (w.rank_lt_left_iff (j,v) i).mpr h
      rw [← he] at hlt
      exact hlt.not_ge (w.rank_bin (i,u)).1
  subst j
  simp only [rank, add_right_inj] at he
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (w.pos i).ne' he))

end ParticleReview.Plateau.Weights
