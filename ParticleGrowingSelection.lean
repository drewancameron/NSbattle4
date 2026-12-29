module

public import ParticleGrowingBase
public import ParticleGrowingSelectionRank
public import Mathlib.Data.Finset.Sort

/-! # Top K labels with a frozen survivor pool

Batch specification in splitting.md §C. A single priority order
determines all K victims. The remaining labels are listed in label
order, matching the one-death enumeration by Fin.succAbove.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d) (k : Width n) (X : Label n → Point d) (o : OrderCode n)

/-- Victims in decreasing mass order, earlier positions breaking ties. -/
def victims (i : Slot k) : Label n := ranking M X o ⟨i.val,by have := i.isLt; have := k.isLt; omega⟩

theorem victims_injective : Function.Injective (victims M k X o) := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Label n => i.val) ((ranking M X o).injective h))

theorem pool_card (v : Slot k → Label n) (hv : Function.Injective v) :
    (Finset.univ.image v)ᶜ.card = n-k.val+1 := by
  rw [Finset.card_compl,Finset.card_image_of_injective _ hv,Finset.card_univ]
  simp only [Slot,Label,Fintype.card_fin]
  have := k.isLt
  omega

def complementList (v : {v : Slot k → Label n // Function.Injective v}) : Pool k → Label n :=
  (Finset.univ.image v.val)ᶜ.orderEmbOfFin (pool_card k _ v.property)

/-- Surviving labels in increasing label order. -/
def survivor : Pool k → Label n :=
  complementList k ⟨victims M k X o,victims_injective M k X o⟩

def cut := M.mass (X (victims M k X o (Fin.last k.val)))

theorem survivor_injective : Function.Injective (survivor M k X o) :=
  (Finset.orderEmbOfFin _ (pool_card k _ (victims_injective M k X o))).injective

theorem survivor_ne_victim (i : Pool k) (j : Slot k) :
    survivor M k X o i ≠ victims M k X o j := by
  have h := Finset.orderEmbOfFin_mem _ (pool_card k _ (victims_injective M k X o)) i
  exact fun he => (Finset.mem_compl.mp h) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)

theorem measurable_victims :
    Measurable (fun p : (Label n → Point d) × OrderCode n => victims M k p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  exact measurable_ranking M ⟨i.val,by have := i.isLt; have := k.isLt; omega⟩

theorem measurable_survivor :
    Measurable (fun p : (Label n → Point d) × OrderCode n => survivor M k p.1 p.2) := by
  have h := (measurable_victims M k).subtype_mk
    (p := Function.Injective) (h := fun p => victims_injective M k p.1 p.2)
  exact (measurable_of_countable (complementList k)).comp h

theorem measurable_cut :
    Measurable (fun p : (Label n → Point d) × OrderCode n => cut M k p.1 p.2) :=
  M.measurable_mass.comp ((measurable_from_prod_countable_left
    (f := fun p : (Label n → Point d) × Label n => p.1 p.2) measurable_pi_apply).comp
      (measurable_fst.prodMk ((measurable_pi_apply (Fin.last k.val)).comp (measurable_victims M k))))

end ParticleReview.Growing
