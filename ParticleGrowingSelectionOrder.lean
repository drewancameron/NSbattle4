module

public import ParticleGrowingSelection
import Mathlib.Order.Fin.Basic

/-! # Strict priority, conservation and the one-death specialization

Every deleted label precedes all the retained labels in the same
permutation-based order. The last deleted label defines the common cut,
which can equal the mass of a survivor. At width one the remaining
labels have the exact enumeration used by the sequential sampler. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d) (k : Width n) (X : Label n → Point d) (o : OrderCode n)

theorem mem_range_survivor (a : Label n) :
    a ∈ Set.range (survivor M k X o) ↔ ∀ j, a ≠ victims M k X o j := by
  unfold survivor complementList
  rw [Finset.range_orderEmbOfFin]
  simp [eq_comm]

theorem label_cases (i : Label n) :
    (∃ a, i = survivor M k X o a) ∨ (∃ a, i = victims M k X o a) := by
  by_cases h : ∃ a, i = victims M k X o a
  · exact Or.inr h
  obtain ⟨a,ha⟩ := (mem_range_survivor M k X o i).mpr (fun j hj => h ⟨j,hj⟩)
  exact Or.inl ⟨a,ha.symm⟩

theorem partition_sum (g : Label n → ℝ) :
    (∑ i, g (survivor M k X o i)) + (∑ j, g (victims M k X o j)) = ∑ i, g i := by
  rw [← Finset.sum_image (survivor_injective M k X o).injOn,
    ← Finset.sum_image (victims_injective M k X o).injOn]
  unfold survivor complementList
  rw [Finset.image_orderEmbOfFin_univ, Finset.sum_compl_add_sum]

/-- The deleted list follows the strict priority order, even among ties. -/
theorem victims_precede {i j : Slot k} (hij : i < j) :
    Batch.precedes M X o (victims M k X o i) (victims M k X o j) :=
  ranking_precedes M X o (i := ⟨i.val,by have := i.isLt; have := k.isLt; omega⟩)
    (j := ⟨j.val,by have := j.isLt; have := k.isLt; omega⟩) hij

/-- No retained label can outrank any victim under the common order. -/
theorem victim_precedes_survivor (j : Slot k) (i : Pool k) :
    Batch.precedes M X o (victims M k X o j) (survivor M k X o i) := by
  let σ := ranking M X o
  let a := survivor M k X o i
  have h : k.val < (σ.symm a).val := by
    by_contra! h
    let l : Slot k := ⟨(σ.symm a).val,Nat.lt_succ_of_le h⟩
    exact survivor_ne_victim M k X o i l (σ.apply_symm_apply a).symm
  let b : Label n := ⟨j.val,by have := j.isLt; have := k.isLt; omega⟩
  have hb : b < σ.symm a := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) h
  have hp := ranking_precedes M X o hb
  change Batch.precedes M X o (victims M k X o j) (σ (σ.symm a)) at hp
  rwa [σ.apply_symm_apply] at hp

theorem mass_survivor_le_cut (i : Pool k) :
    M.mass (X (survivor M k X o i)) ≤ cut M k X o := by
  rcases victim_precedes_survivor M k X o (Fin.last k.val) i with h|⟨h,_⟩
  · exact h.le
  · exact h.le

theorem cut_le_victim (j : Slot k) :
    cut M k X o ≤ M.mass (X (victims M k X o j)) := by
  rcases (Fin.le_last j).lt_or_eq with h|h
  · rcases victims_precede M k X o h with h'|⟨h',_⟩
    · exact h'.le
    · exact h'.le
  · rw [h]; exact le_rfl

/-- With one death the chosen label agrees for every order and cloud. -/
theorem victims_zero (i : Slot (0 : Width n)) :
    victims M (0 : Width n) X o i = victim M.toSamplerData X o := by
  rw [show i = (0 : Slot (0 : Width n)) from (Fin.eq_zero (i : Fin 1))]
  exact ranking_zero M X o

/-- The survivor map is the same function of the parent index on each row. -/
theorem survivor_zero (i : Pool (0 : Width n)) :
    survivor M (0 : Width n) X o i = (victim M.toSamplerData X o).succAbove i := by
  have he : (victim M.toSamplerData X o).succAbove = survivor M (0 : Width n) X o := by
    apply Finset.orderEmbOfFin_unique _ _ (Fin.strictMono_succAbove _)
    intro j
    rw [Finset.mem_compl]
    rintro h
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp h
    change victims M (0 : Width n) X o l = _ at hl
    rw [victims_zero] at hl
    exact Fin.succAbove_ne _ _ hl.symm
  exact congrFun he.symm i

end ParticleReview.Growing
