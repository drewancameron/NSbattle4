module

public import ParticleSectionResponseData
public import ParticleSectionPrimitiveBounds
public import ParticleSectionLiveBound
import all ParticleSectionFluid
import all ParticleSectionTotal

/-! # The response on a single clock cell

The conditional expectations in the step function may be evaluated at
the current time with a bounded error in unnormalised record units. -/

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

theorem SectionEquation.measurable_primitive (E : SectionEquation D Q z f B H K)
    (s : ℝ) : Measurable (sectionPrimitive B H s) :=
  (measurable_sectionPrimitive E.measurable H).of_uncurry_left

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F) (E : SectionEquation D Q z f B H K)
include S E

theorem responseStep_bound (n j : ℕ) (ζ : DirectNoise X Ω n) :
    |responseStep π μ z F f B H j ζ| ≤ 4 * population n := by
  have hp := E.primitive _ (responseTime_mem E.horizon n j)
  have hw : remainingWeight n (j+1) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
  have hn : 0 < population n := by unfold population; positivity
  unfold responseStep
  dsimp only
  rw [abs_mul,abs_of_pos hn,mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (show 0 < remainingWeight n (j+1) from Real.exp_pos _)]
  refine (add_le_add (mul_le_mul hw ((abs_sub ..).trans
    (add_le_add (abs_directPrediction_le μ z F E.unit _) (Growing.live_bound E.unit j _)))
    (abs_nonneg _) zero_le_one) ((abs_sub ..).trans
      (add_le_add (abs_directPrediction_le μ z F hp _)
        (abs_inflow_le S.rank S.uniform hp n j)))).trans (by norm_num)

theorem responseStep_measurable (n j : ℕ) :
    Measurable (responseStep (n := n) π μ z F f B H j) := by
  have hp := (Slice.measurable_past S.rank S.draw n j).snd
  have hm := (History.measurable_liveMean E.mark n j).comp
        (measurable_directHistory S.rank S.draw n)
  exact ((((measurable_directPrediction μ S.rank S.draw E.mark n).comp hp).sub hm).const_mul
    _ |>.add (((measurable_directPrediction μ S.rank S.draw (E.measurable_primitive _) n).comp
      hp).sub_const _) |>.const_mul _)

private theorem response_prediction_change (hs : s ∈ Icc 0 H)
    (ht : |responseTime n j H - s| ≤ 1 / population n) (ζ : DirectNoise X Ω n) :
    let Y := (Slice.past z F j ζ).2
    let U (u : ℝ) := directPrediction μ z F (sectionPrimitive B H u) Y -
      inflow π z n j (sectionPrimitive B H u)
    |population n * (U (responseTime n j H) - U s)| ≤ 2 * K := by
  intro Y U
  let t := responseTime n j H
  let P := sectionPrimitive B H
  have hn : 0 < population n := by unfold population; positivity
  have hb (x) : |P t x - P s x| ≤ K / population n :=
    (sectionPrimitive_lipschitz E.measurable E.bound H t s x).trans
      ((mul_le_mul_of_nonneg_left ht E.nonneg).trans_eq (by ring))
  have hm := E.measurable_primitive
  have h1 := E.primitive t (responseTime_mem E.horizon n j)
  have h2 := E.primitive s hs
  have hp : |directPrediction μ z F (P t) Y - directPrediction μ z F (P s) Y| ≤
      K / population n := by
    unfold directPrediction
    rw [← integral_sub (integrable_freshBirth μ S.rank S.draw (hm t) h1 Y)
      (integrable_freshBirth μ S.rank S.draw (hm s) h2 Y)]
    simpa using norm_integral_le_of_norm_le_const (μ := directEventLaw μ n)
      (f := fun e => P t (freshBirth z F Y e) - P s (freshBirth z F Y e))
      (C := K / population n) (ae_of_all _ fun e => hb _)
  have hu : |inflow π z n j (P t) - inflow π z n j (P s)| ≤ K / population n := by
    have ht' : Integrable (P t) π := .of_bound (hm t).aestronglyMeasurable 1 (ae_of_all _ h1)
    have hs' : Integrable (P s) π := .of_bound (hm s).aestronglyMeasurable 1 (ae_of_all _ h2)
    rw [inflow,inflow,← sub_div,← integral_sub ht'.integrableOn hs'.integrableOn,
      abs_div,abs_of_pos (radius_pos n j),div_le_iff₀ (radius_pos n j),← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x)).trans_eq ?_
    rw [cut_mass S.rank S.uniform ⟨(radius_pos n j).le,radius_le_one n j⟩]
  unfold U
  rw [abs_mul,abs_of_pos hn,sub_sub_sub_comm]
  exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add hp hu)) hn.le).trans_eq
    (by field_simp; ring)

theorem response_step_gap (hs : s ∈ Icc 0 H) (ζ : DirectNoise X Ω n) :
    let i := NestedSampling.completed n s
    let Y := (Slice.past z F i ζ).2
    let P := sectionPrimitive B H s
    |responseStep π μ z F f B H i ζ -
      (exp (-s) * (population n * (directPrediction μ z F f Y -
        History.liveMean f n i (directHistory z F n ζ))) +
       population n * (directPrediction μ z F P Y - inflow π z n i P))| ≤ 2 + 2*K := by
  intro i Y P
  let d := directPrediction μ z F f Y - History.liveMean f n i (directHistory z F n ζ)
  have hd : |d| ≤ 2 := (abs_sub ..).trans ((add_le_add
    (abs_directPrediction_le μ z F E.unit Y) (Growing.live_bound E.unit i _)).trans_eq (by norm_num))
  have hn : 0 < population n := by unfold population; positivity
  obtain ⟨_,_,_,ht,hw⟩ := response_clock n hs
  have h1 : |population n * ((remainingWeight n (i+1) - exp (-s)) * d)| ≤ 2 := by
    rw [abs_mul,abs_of_pos hn,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hw hd (abs_nonneg _) (by positivity))
      hn.le).trans_eq (by field_simp)
  have h2 := S.response_prediction_change E hs ht ζ
  dsimp only at h2
  rw [abs_le] at h1 h2 ⊢
  unfold responseStep
  dsimp only
  unfold P at *
  unfold d Y at *
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

end SectionRun
end ParticleReview.Growing
