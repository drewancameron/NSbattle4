module

public import ParticleWeightedTransfer
public import ParticleIntrinsicReentry
public import ParticleIntrinsicRatio

/-! # Centred root-scale approximation on the increasing-score product

The approximation controls all completed events up to a fixed horizon,
including the initial cloud. The approximants preserve the prior mean.
The same sequence works for every selector, with rates allowed to depend
on that selector. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m : ℕ} {hm : 0 < m}

/-- Bounded, mean-preserving approximations with vanishing error in
probability on the root-population scale, uniformly over rows and event time. -/
def RootApprox (D : Run ν down hm) (H : ℝ) (u : ℝ × Y → ℝ) : Prop :=
  Measurable u ∧ Integrable u (prior ν) ∧
  ∃ v : ℕ → ℝ × Y → ℝ, (∀ k, Measurable (v k)) ∧
    (∀ k, ∃ B : ℝ, ∀ x, |v k x| ≤ B) ∧
    (∀ k, (∫ y, v k y ∂prior ν) = ∫ y, u y ∂prior ν) ∧
    ∀ C : Selector (ℝ × Y) Mix.Weight, ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop, ∀ n,
        (targetLaw (Plateau.witness m hm) (prior ν) n).real
          {ζ | ∃ j ≤ completed n H, ε ≤ |Real.sqrt (population n) *
            D.mixed.targetTotal C n ζ j (u - v k)|} ≤ η

namespace RootApprox

variable {D : Run ν down hm} {H : ℝ} {u w : ℝ × Y → ℝ}

private theorem integrable_of_bound (hu : Measurable u) (bu : ∃ B : ℝ, ∀ x, |u x| ≤ B) :
    Integrable u (prior ν) := by
  obtain ⟨B,b⟩ := bu
  exact .of_bound hu.aestronglyMeasurable B (ae_of_all _ b)

/-- A bounded mark can be used at every truncation level. -/
theorem bounded (hu : Measurable u) (bu : ∃ B : ℝ, ∀ x, |u x| ≤ B) : RootApprox D H u := by
  refine ⟨hu,integrable_of_bound hu bu,fun _ => u,fun _ => hu,fun _ => bu,fun _ => rfl,?_⟩
  intro C ε hε η hη
  exact Eventually.of_forall fun k n => by
    simp only [Lift.targetTotal_sub]
    simp [hε.not_ge,hη.le]

/-- Two approximants may use the same truncation index. The linearity
identity holds on each row, including repeated locations and index zero. -/
theorem add (hu : RootApprox D H u) (hw : RootApprox D H w) :
    RootApprox D H (fun x => u x + w x) := by
  obtain ⟨hu,iu,v,hv,bv,mv,ev⟩ := hu
  obtain ⟨hw,iw,z,hz,bz,mz,ez⟩ := hw
  refine ⟨hu.add hw,iu.add iw,fun k x => v k x + z k x,
    fun k => (hv k).add (hz k),fun k => ?_,fun k => ?_,?_⟩
  · obtain ⟨B,b⟩ := bv k
    obtain ⟨A,a⟩ := bz k
    exact ⟨B + A,fun x => (abs_add_le _ _).trans (add_le_add (b x) (a x))⟩
  · rw [integral_add (integrable_of_bound (hv k) (bv k)) (integrable_of_bound (hz k) (bz k)),
      integral_add iu iw,mv k,mz k]
  intro C ε hε η hη
  filter_upwards [ev C _ (half_pos hε) _ (half_pos hη),
    ez C _ (half_pos hε) _ (half_pos hη)] with k ek fk
  intro n
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add (ek n) (fk n)).trans_eq (add_halves η)))
  rintro ζ ⟨j,hj,herr⟩
  have hform : (fun x => u x + w x) - (fun x => v k x + z k x) =
      fun x => 1 * (u - v k) x + 1 * (w - z k) x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [hform,Lift.targetTotal_linear_pair,one_mul,one_mul,mul_add] at herr
  by_cases h : ε/2 ≤ |Real.sqrt (population n) * D.mixed.targetTotal C n ζ j (u - v k)|
  · exact Or.inl ⟨j,hj,h⟩
  · exact Or.inr ⟨j,hj,by linarith only [h,herr.trans (abs_add_le _ _)]⟩

/-- Multiplying a mark by an arbitrary real constant preserves the property. -/
theorem scale (hu : RootApprox D H u) (a : ℝ) : RootApprox D H (fun x => a * u x) := by
  obtain ⟨hu,iu,v,hv,bv,mv,ev⟩ := hu
  refine ⟨measurable_const.mul hu,iu.const_mul a,fun k x => a * v k x,
    fun k => measurable_const.mul (hv k),fun k => ?_,fun k => ?_,?_⟩
  · obtain ⟨B,b⟩ := bv k
    refine ⟨|a| * B,fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)
  · rw [integral_const_mul,integral_const_mul,mv k]
  intro C ε hε η hη
  have ha : 0 < |a| + 1 := by positivity
  filter_upwards [ev C _ (div_pos hε ha) η hη] with k ek
  intro n
  refine (measureReal_mono ?_).trans (ek n)
  rintro ζ ⟨j,hj,herr⟩
  have hform : (fun x => a * u x) - (fun x => a * v k x) =
      fun x => a * (u - v k) x + 0 * u x := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [hform,Lift.targetTotal_linear_pair,zero_mul,add_zero,mul_left_comm,abs_mul] at herr
  refine ⟨j,hj,(div_le_iff₀ ha).mpr ?_⟩
  rw [mul_comm]
  exact herr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

end RootApprox
end ParticleReview.Intrinsic
