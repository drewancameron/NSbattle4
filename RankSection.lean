module

public import AngularTrace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Measurable representatives of likelihood ranks

One fixed unit ray from the minimum supplies representatives of every positive
mass. The minimum itself supplies rank zero. A bijective quantile map then
selects a representative for each point of a standard Borel target. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
namespace NestedSampling
variable {d : ℕ}

/-- The physical mass map has a measurable section on its entire range,
including the rank of the potential minimum. -/
theorem exists_massSection (M : Model d) :
    ∃ g : ℝ → Point d, Measurable g ∧ ∀ a ∈ Ico (0:ℝ) 1, M.mass (g a) = a := by
  classical
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨w,hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
  let W : sphere (0 : Point d) 1 := ⟨w,mem_sphere_zero_iff_norm.mpr hw⟩
  let p (a : Ioo (0:ℝ) 1) := M.shellPoint m (M.energyMassIso.symm a) W
  have hv : Continuous (fun a : Ioo (0:ℝ) 1 => (M.energyMassIso.symm a : ℝ)) :=
    continuous_subtype_val.comp (f := M.energyMassIso.symm) M.energyMassIso.symm.continuous
  have hp : Continuous p :=
    (M.continuous_shellPoint hm).comp
      (f := fun a => ((M.energyMassIso.symm a : ℝ),W)) (hv.prodMk continuous_const)
  refine ⟨fun a => if ha : a ∈ Ioo (0:ℝ) 1 then p ⟨a,ha⟩ else m,
    hp.measurable.dite (g := fun _ => m) measurable_const measurableSet_Ioo,?_⟩
  intro a ha
  rcases ha.1.eq_or_lt with h | h
  · subst a
    simp [M.mass_eq_zero_iff,hm]
  · have hi : a ∈ Ioo (0:ℝ) 1 := ⟨h,ha.2⟩
    simp only [dite_eq_left hi]
    exact M.mass_shellPoint_inverse hm ⟨a,hi⟩ W

/-- The inverse rank is measurable by the measurable embedding theorem.
Composing it with the radial section gives an exact right inverse at every
target point. -/
theorem exists_quantileSection (M : Model d) {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (Q : ℝ → E) (hQ : Measurable Q)
    (hbij : BijOn Q (Ico (0:ℝ) 1) univ) :
    ∃ g : E → Point d, Measurable g ∧ ∀ y, Q (M.mass (g y)) = y := by
  have : StandardBorelSpace (Ico (0:ℝ) 1) := measurableSet_Ico.standardBorel
  let F : Ico (0:ℝ) 1 → E := fun a => Q a
  have hF : Measurable F := hQ.comp measurable_subtype_coe
  have hinj : Function.Injective F :=
    fun a b hab => Subtype.ext (hbij.injOn a.2 b.2 hab)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨a,ha,h⟩ := hbij.surjOn (mem_univ y)
    exact ⟨⟨a,ha⟩,h⟩
  obtain ⟨R,hR⟩ := hsurj.hasRightInverse
  have hmeas : Measurable R := (hF.measurableEmbedding hinj).measurable_comp_iff.mp
    (by rw [hR.comp_eq_id]; exact measurable_id)
  obtain ⟨p,hp,hsection⟩ := exists_massSection M
  refine ⟨fun y => p (R y),hp.comp hmeas.subtype_val,fun y => ?_⟩
  rw [hsection _ (R y).2]
  exact hR y

end NestedSampling
