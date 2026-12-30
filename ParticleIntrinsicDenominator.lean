module

public import ParticleIntrinsicGeometric
public import ParticleIntrinsicHistory
public import ParticleIntrinsicPrefix
public import ParticleIntrinsicLast

/-! # Inverse moments without a search horizon

The initial cloud and the first N births pay for every possible reporting
time. The product estimate uses a conditional negative moment per birth.
It does not require the new points to be independent. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview
namespace Menu.Lift
open Intrinsic

variable {d : ℕ} {E : Type*} [MeasurableSpace E] {ι : Type} [MeasurableSpace ι]
    {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ}
    {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K) [D.Joint] (C : Selector E ι)

/-- The index may inspect the entire input. The negative moment bound is
independent of that index, the selector and the population above sixteen. -/
theorem inverse_total (hL : Measurable L) (hpos : ∀ x, 0 < L x) (h1 : ∀ x, L x ≤ 1)
    (hlaw : π.map L = unitDraw) (n : ℕ) (hn : 16 ≤ population n)
    (hbirth : ∀ (k : ℕ) (X : Label n → E),
      Integrable (fun b => L (D.targetEventBirth C k X b) ^ (-(8 / population n)))
        (eventLaw M.toSamplerData n) ∧
      (∫ b, L (D.targetEventBirth C k X b) ^ (-(8 / population n))
        ∂eventLaw M.toSamplerData n) ≤ 1 / (1 - 8 / population n))
    {J : TargetNoise M E n → ℕ} (hJ : Measurable J) :
    let Z := fun ζ => D.targetTotal C n ζ (J ζ) L
    (∀ ζ, 0 < Z ζ) ∧ Integrable (fun ζ => (Z ζ)⁻¹ ^ 8) (targetLaw M π n) ∧
      (∫ ζ, (Z ζ)⁻¹ ^ 8 ∂targetLaw M π n) ≤ Real.exp 40 := by
  intro Z
  let f (x : E) := L x ^ (-(8 / population n))
  let G := fun ζ : TargetNoise M E n => (∏ i, f (ζ.1 i)) *
    ∏ i ∈ Finset.range (n+2), f (D.targetBirth C n ζ (i+1))
  have hg : Measurable f := by unfold f; fun_prop
  have hf (x : E) : 0 ≤ f x := (Real.rpow_pos_of_pos (hpos x) _).le
  obtain ⟨hc,hi,he,hb⟩ := negative_cost hL hlaw n hn
  obtain ⟨hG,hE⟩ := D.history_product C hg hf hi hc.le he.le n hbirth (n+2)
  have hle (ζ) : 0 < Z ζ ∧ (Z ζ)⁻¹ ^ 8 ≤ (r 1)⁻¹ ^ 8 * G ζ :=
    geometric_inverse n (fun i => L (ζ.1 i)) (fun i => L (D.targetBirth C n ζ (i+1)))
      (fun i => hpos _) (fun i => hpos _)
      (D.prefix_lower C (fun x => (hpos x).le) h1 n ζ (J ζ))
  have hZ : Measurable Z := D.measurable_targetTotal_index C hL hJ
  have hint : Integrable (fun ζ => (Z ζ)⁻¹ ^ 8) (targetLaw M π n) := by
    refine (hG.const_mul ((r 1)⁻¹ ^ 8)).mono'
      (hZ.inv.pow_const 8).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Z ζ)⁻¹ ^ 8)]
    exact (hle ζ).2
  refine ⟨fun ζ => (hle ζ).1,hint,
    (integral_mono hint (hG.const_mul ((r 1)⁻¹ ^ 8)) fun ζ => (hle ζ).2).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hE.trans
    (mul_le_mul hb hb (by positivity) (Real.exp_pos _).le)) (by positivity)).trans_eq ?_
  rw [r,Real.exp_neg,inv_inv,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  norm_num

end Menu.Lift

namespace Intrinsic
open Menu
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m : ℕ} {hm : 0 < m} (D : Run ν up hm)

theorem down_inverse (C : Selector (ℝ × Y) Mix.Weight)
    (n : ℕ) (hn : 16 ≤ population n)
    {J : TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ} (hJ : Measurable J) :
    let Z := fun ζ => D.mixed.targetTotal C n ζ (J ζ) down
    let P := targetLaw (Plateau.witness m hm) (prior ν) n
    (∀ ζ, 0 < Z ζ) ∧ Integrable (fun ζ => (Z ζ)⁻¹ ^ 8) P ∧
      (∫ ζ, (Z ζ)⁻¹ ^ 8 ∂P) ≤ Real.exp 40 := by
  have := D.mixedJoint
  exact D.mixed.inverse_total C measurable_down (fun x => (down_mem x).1)
    (fun x => (down_mem x).2) (down_map ν) n hn (fun k X => (birth_inverse D C n hn k X).2) hJ

end Intrinsic
end ParticleReview
