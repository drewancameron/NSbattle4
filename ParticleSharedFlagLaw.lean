module

public import ParticleSharedCoupling
public import ParticleSliceRetained

/-! # A fair choice between full and retained redraws on a two-flag plateau

The retained branch uses the actual seed flag. One fair draw chooses the
section for the entire pool. At the half cut the two retained probabilities
are 3/4 and 1/4, whereas the full probability is 1/2. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ENNReal
namespace ParticleReview.Shared.Flag
open Slice.Example

abbrev prior := ν.prod unitDraw
abbrev Aux := Unit ⊕ Fin 2

def D : Kernel (Fin 2 × ℝ) Aux where
  toFun x := (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inl () : Aux) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inr x.1 : Aux)
  measurable' := (measurable_of_countable (fun i : Fin 2 =>
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inl () : Aux) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inr i : Aux))).comp measurable_fst

theorem D_eq (x : Fin 2 × ℝ) :
    D x = (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inl () : Aux) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inr x.1 : Aux) := rfl

instance : IsMarkovKernel D :=
  ⟨fun x => ⟨by simp [D_eq, ENNReal.inv_two_add_inv_two]⟩⟩

/-- Redraw the second coordinate at a retained first coordinate. -/
def line : Kernel (Fin 2) (Fin 2 × ℝ) := Kernel.id ×ₖ Kernel.const (Fin 2) unitDraw

theorem line_apply (t : Fin 2) : line t = unitDraw.map (Prod.mk t) := by
  rw [line, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]

/-- The section of the auxiliary value. -/
def Q : Kernel Aux (Fin 2 × ℝ) where
  toFun := Sum.elim (fun _ => prior) line
  measurable' := Measurable.sumElim measurable_const line.measurable

@[simp] theorem Q_inl (u : Unit) : Q (Sum.inl u) = prior := rfl

theorem Q_inr (t : Fin 2) : Q (Sum.inr t) = unitDraw.map (Prod.mk t) := line_apply t

/-- The retained section is the second-coordinate redraw of the pool example. -/
theorem Q_redraw (p : Fin 2 × ℝ) : Q (Sum.inr p.1) = Menu.redrawSnd unitDraw p := by
  rw [Q_inr, Menu.redrawSnd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod]

instance : IsMarkovKernel Q :=
  ⟨fun w => by
    cases w with
    | inl u => rw [Q_inl]; infer_instance
    | inr t => rw [Q_inr]; infer_instance⟩

/-- The law of the auxiliary value under the prior. -/
def η : Measure Aux :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (Sum.inl () : Aux) + (2⁻¹ : ℝ≥0∞) • ν.map Sum.inr

instance : IsProbabilityMeasure η :=
  ⟨by simp [η, ENNReal.inv_two_add_inv_two]⟩

/-- The seed with its auxiliary value has the auxiliary law with its
section. This is the joint identity for the shared comparison. -/
theorem joint : (prior ⊗ₘ D).map Prod.swap = η ⊗ₘ Q := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hl : Measurable fun x : Fin 2 × ℝ => f (Sum.inl (), x) := hf.comp measurable_prodMk_left
  have hr : Measurable fun x : Fin 2 × ℝ => f (Sum.inr x.1, x) :=
    hf.comp ((measurable_inr.comp measurable_fst).prodMk measurable_id)
  have hQ : Measurable fun w => ∫⁻ x, f (w,x) ∂Q w := hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf measurable_swap, Measure.lintegral_compProd (f := fun p => f p.swap) (hf.comp measurable_swap),
    Measure.lintegral_compProd hf]
  have hD (x : Fin 2 × ℝ) : ∫⁻ w, f (Prod.swap (x,w)) ∂D x =
      2⁻¹ * f (Sum.inl (), x) + 2⁻¹ * f (Sum.inr x.1, x) := by
    have hm : Measurable fun w : Aux => f (Prod.swap (x,w)) := hf.comp measurable_prodMk_right
    rw [D_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    rfl
  simp_rw [hD]
  rw [lintegral_add_left (hl.const_mul _), lintegral_const_mul _ hl, lintegral_const_mul _ hr,
    η, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hQ, lintegral_map hQ measurable_inr, Q_inl]
  congr 2
  rw [lintegral_prod _ hr.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [Q_inr, lintegral_map (f := fun x => f (Sum.inr t, x)) (hf.comp measurable_prodMk_left)
    measurable_prodMk_left]

instance atomless (w : Aux) : NullSingletonClass ((Q w).map z) := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  cases w with
  | inl u => rw [Q_inl,prior,uniform]; infer_instance
  | inr i =>
    have hac : ((Measure.dirac i).prod unitDraw).map z ≪ prior.map z :=
      ((Pool.dirac_ac ν full i).prod Measure.AbsolutelyContinuous.rfl).map measurable_z
    rw [prior,uniform,Measure.dirac_prod] at hac
    rw [Q_inr]
    exact ⟨fun _ => hac (measure_singleton _)⟩

local instance : DiscreteMeasurableSpace Aux :=
  ⟨fun _ => measurableSet_sum_iff.mpr ⟨(Set.to_countable _).measurableSet,
    (Set.to_countable _).measurableSet⟩⟩

theorem available : Nonempty (Draws D Q z unitDraw unitDraw) := draws D Q measurable_z

theorem retained_exact (a : ℝ) (x : Fin 2 × ℝ) :
    Slice.exact (Q (Sum.inr x.1)) z a x =
      (Slice.exact unitDraw (fun y => z (x.1,y)) a x.2).map (Prod.mk x.1) := by
  ext B hB
  have hz : Measurable (fun y => z (x.1,y)) := measurable_z.comp measurable_prodMk_left
  have hs := measurableSet_lt measurable_z (measurable_const (a := a))
  rw [Q_inr,Slice.exact_apply _ measurable_z a x hB,
    Measure.map_apply measurable_prodMk_left hs, Measure.map_apply measurable_prodMk_left (hs.inter hB),
    Measure.map_apply measurable_prodMk_left hB,
    Slice.exact_apply _ hz a x.2 (measurable_prodMk_left hB)]
  rw [preimage_inter,show Prod.mk x.1 ⁻¹' {y | z y < a} = {y | z (x.1,y) < a} from rfl]
  split
  · by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem (show x.2 ∈ Prod.mk x.1 ⁻¹' B from hx)]
      rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x.2 ∉ Prod.mk x.1 ⁻¹' B from hx)]
  · rfl

end ParticleReview.Shared.Flag
