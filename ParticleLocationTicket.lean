module

public import ParticleLocationPull
public import ParticleConullDraw

/-! # One measurable proposal draw for all shapes

The ticket records a move with tag one and a new auxiliary point,
or a hold with tag zero. Its law depends on the shape and the physical
seed. Only the moving density is pulled back to the auxiliary prior. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location.Family

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
    (F : Family E π) (M : Model d) (e : Point d → E) (he : Measurable e) (hp : M.prior.map e = π)

def ticket (p : Gate.Shape) (a : E) : Measure (ℝ × Point d) :=
  (M.prior.withDensity (fun x => ENNReal.ofReal (F.w p a (e x)))).map (Prod.mk (1:ℝ)) +
    ENNReal.ofReal (1 - ∫ b, F.w p a b ∂π) • Measure.dirac (0,0)

include he in
theorem measurable_ticket {V : Set (ℝ × Point d)} (hV : MeasurableSet V) :
    Measurable fun z : Gate.Shape × E => F.ticket M e z.1 z.2 V := by
  have hw : Measurable fun z : (Gate.Shape × E) × E => F.w z.1.1 z.1.2 z.2 :=
    F.measurable.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hx : Measurable fun z : (Gate.Shape × E) × Point d => F.w z.1.1 z.1.2 (e z.2) :=
    hw.comp (measurable_fst.prodMk (he.comp measurable_snd))
  have h : Measurable (Prod.mk (1:ℝ) : Point d → ℝ × Point d) := measurable_prodMk_left
  simp only [ticket,Measure.add_apply,Measure.map_apply h hV,withDensity_apply _ (h hV),
    Measure.smul_apply,smul_eq_mul]
  refine (hx.ennreal_ofReal.lintegral_prod_right' (ν := M.prior.restrict (_ ⁻¹' V))).add ?_
  exact (measurable_const.sub (hw.stronglyMeasurable.integral_prod_right'
    (ν := π)).measurable).ennreal_ofReal.mul measurable_const

omit [IsProbabilityMeasure π] in
include he hp in
theorem ticket_prob (p : Gate.Shape) (a : E) : IsProbabilityMeasure (F.ticket M e p a) := by
  have h : Measurable (Prod.mk (1:ℝ) : Point d → ℝ × Point d) := measurable_prodMk_left
  have hi : Integrable (fun x => F.w p a (e x)) M.prior :=
    .of_bound ((F.section_measurable p a).comp he).aestronglyMeasurable F.bound
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (F.nonneg p a _)]; exact F.le p a _)
  have hnn : 0 ≤ ∫ y, F.w p a y ∂π := integral_nonneg (F.nonneg p a)
  constructor
  rw [ticket,Measure.add_apply,Measure.map_apply h MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.smul_apply,
    measure_univ,smul_eq_mul,mul_one,← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => F.nonneg p a (e x)),F.pull_integral e he hp,
    ← ENNReal.ofReal_add hnn (sub_nonneg.mpr (F.mass p a)),add_sub_cancel,ENNReal.ofReal_one]

include he hp in
theorem exists_ticket_draw :
    ∃ g : Gate.Shape × E → Point d × ℝ → ℝ × Point d, Measurable (Function.uncurry g) ∧
      ∀ z, (M.toSamplerData.proposal.prod unitDraw).map (g z) = F.ticket M e z.1 z.2 := by
  let K : Kernel (Gate.Shape × E) (ℝ × Point d) := {
    toFun := fun z => F.ticket M e z.1 z.2
    measurable' := Measure.measurable_of_measurable_coe _ fun _ hV => F.measurable_ticket M e he hV }
  let : IsMarkovKernel K := ⟨fun z => F.ticket_prob M e he hp z.1 z.2⟩
  exact Conull.attempt_draw M K

end ParticleReview.Location.Family
