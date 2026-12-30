module

public import ParticleSectionResponseStep
public import ParticleSectionResponseEdge

/-! # Prediction at the primitive and the centred backward equation

At the geometric reference radius the primitive is zero on the omitted
ranks. At the realised cut its missing integral is quadratic in the
cut error. The arbitrary original mark only enters through the difference
of the prediction and the live mean, where the two cut integrals cancel.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {B : ℝ → X → ℝ} {H K s : ℝ} {n j : ℕ}

private theorem centered_response (π : Measure X) [IsProbabilityMeasure π] (z : X → ℝ)
    {g h u : X → ℝ} (hg : Integrable g π) (hh : Integrable h π) (hu : Integrable u π)
    (c : ℝ) (t : Slice.Past X n j) :
    let R := fun v => recordSum z v t - fluid π z n j v
    R (fun x => c * (g x - h x) + u x) = c * (R g - R h) + R u := by
  intro R
  have hr : recordSum z (fun x => g x - h x) t = recordSum z g t - recordSum z h t := by
    simp only [recordSum,Finset.sum_sub_distrib]
    ring
  have hsub : Integrable (fun x => g x - h x) π := hg.sub hh
  have hi (i : ℕ) :
      inflow π z n i (fun x => c * (g x - h x) + u x) =
      c * (inflow π z n i g - inflow π z n i h) + inflow π z n i u := by
    unfold inflow
    rw [integral_add ((hsub.const_mul c).integrableOn) hu.integrableOn,
        integral_const_mul,integral_sub hg.integrableOn hh.integrableOn]
    ring
  unfold R
  rw [recordSum_add,recordSum_const_mul,hr]
  unfold fluid
  simp_rw [hi]
  rw [integral_add (hsub.const_mul c) hu,integral_const_mul,integral_sub hg hh,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
  ring

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F) (E : SectionEquation D Q z f B H K)
include S E

theorem response_equation (hs : s ∈ Icc 0 H) (t : Slice.Past X n j) :
    let R := fun g => recordSum z g t - fluid π z n j g
    R (B s) = exp (-s) * sectionDeviation π D Q z f (exp (-s)) t +
      R (maskedStep D Q z (exp (-s)) (sectionPrimitive B H s)) := by
  intro R
  have hint {g : X → ℝ} (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1) :
      Integrable (maskedStep D Q z (exp (-s)) g) π :=
    .of_bound (measurable_maskedStep D Q S.rank _ hg).aestronglyMeasurable 1
      (ae_of_all _ (abs_maskedStep D Q S.rank _ hb))
  have hc : Integrable (fun x => if z x < exp (-s) then f x else 0) π :=
    (show Integrable f π from .of_bound E.mark.aestronglyMeasurable 1
      (ae_of_all _ E.unit)).indicator (measurableSet_lt S.rank measurable_const)
  rw [funext (E.equation s hs)]
  exact centered_response π z (hint E.mark E.unit) hc
    (hint (E.measurable_primitive s) (E.primitive s hs)) _ t

theorem response_prediction (hs : s ∈ Icc 0 H) {b : ℝ}
    {t : Slice.Past X n j} (ho : PastOrdered z t) (hg : MeshGood D Q z t b)
    (o : OrderCode n) (ha : cut z t.2 o ∈ Icc (0:ℝ) 1)
    (hj : j / population n ≤ H) (hl : exp (-s) ≤ radius n j) :
    let a := cut z t.2 o
    let P := sectionPrimitive B H s
    let T := maskedStep D Q z a P
    |population n * (directPrediction μ z F P t.2 - inflow π z n j P) -
      (recordSum z T t - fluid π z n j T)| ≤
      1 + b + (1+K) * population n * exp (2*H) * |a-radius n j|^2 := by
  intro a P T
  let N := population n
  let r := radius n j
  let I (v : ℝ) := ∫ x in {x | z x < v}, P x ∂π
  have hn : 0 < N := by unfold N population; positivity
  have hm := E.measurable_primitive s
  have hb := E.primitive s hs
  have hp : |N * directPrediction μ z F P t.2 - recordSum z T t| ≤ 1+b :=
    (ho.prediction_error S.rank S.draw S.law hm hb o).trans (add_le_add le_rfl (hg.2 a))
  have hf : |fluid π z n j T - N / r * I a| ≤ N * exp (2*H) * |a-r|^2 :=
    fluid_maskedStep_flat S.joint S.rank S.uniform hm hb ha hj
  have he := response_edge S.rank S.uniform E.measurable E.bound E.nonneg E.toSectionVolterra.support hs
    ha ⟨(radius_pos n j).le,radius_le_one n j⟩ hl
  have hr : 0 < r := radius_pos _ _
  have hi : |N / r * I a - N * inflow π z n j P| ≤ K * N * exp (2*H) * |a-r|^2 := by
    change |N / r * I a - N * (I r / r)| ≤ _
    rw [show N * (I r / r) = N / r * I r by ring,← mul_sub,abs_mul,
      abs_of_pos (div_pos hn hr),div_eq_mul_inv]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left
      ((inv_radius_le_exp n j).trans (Real.exp_le_exp.mpr hj)) hn.le) he
      (abs_nonneg _) (mul_nonneg hn.le (Real.exp_pos _).le)
    refine h.trans_eq ?_
    rw [two_mul H,Real.exp_add]
    ring
  change |N * (directPrediction μ z F P t.2 - inflow π z n j P) -
      (recordSum z T t - fluid π z n j T)| ≤ 1 + b + (1+K) * N * exp (2*H) * |a-r|^2
  rw [abs_le] at hp hf hi ⊢
  constructor <;> linarith only [hp.1,hp.2,hf.1,hf.2,hi.1,hi.2]

end SectionRun
end ParticleReview.Growing
