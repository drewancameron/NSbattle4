module

public import ParticleLocationMatrix
public import ParticleHardPair
import Mathlib.Algebra.Polynomial.Roots

/-! # Diffuse diagonal levels of a two-label location proposal

The diagonal level is a rational function of the two coordinate
differences. For each prescribed seed and first coordinate of the
second label, clearing the denominator gives a nonzero polynomial
in the remaining coordinate. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Location
open Gate Mix.Covariance

variable {τ : ℝ}

private theorem pair_identity (u v : ℝ) (hτ : 0 < τ) :
    (1 + u^2 / 4 / (τ + (u^2 + v^2) / 4) + u*v / 4 / (τ + (u^2 + v^2) / 4))^2 +
    (u*v / 4 / (τ + (u^2 + v^2) / 4) + (1 + v^2 / 4 / (τ + (u^2 + v^2) / 4)))^2 =
      2 + (u+v)^2 * (8*τ + 3*(u^2 + v^2)) / (4*τ + u^2 + v^2)^2 := by
  rw [show τ + (u^2 + v^2) / 4 = (4*τ + u^2 + v^2) / 4 by ring]
  simp only [div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0)]
  have hd : 0 < 4*τ + u^2 + v^2 := by positivity
  field_simp
  ring

theorem pair_level (x y : ℝ × ℝ) (hτ : 0 < τ) :
    level (shape hτ (Hard.pair x y)) (1,1) =
      2 + (x.1-y.1 + (x.2-y.2))^2 * (8*τ + 3*((x.1-y.1)^2 + (x.2-y.2)^2)) /
        (4*τ + (x.1-y.1)^2 + (x.2-y.2)^2)^2 := by
  obtain ⟨hx,hy,hc⟩ := (Hard.pair_valid x y).entries hτ
  have h₁ : diagX (Hard.pair x y) = (x.1-y.1)^2 / 4 := by
    norm_num [diagX,Hard.pair,features]
    ring
  have h₂ : diagY (Hard.pair x y) = (x.2-y.2)^2 / 4 := by
    norm_num [diagY,Hard.pair,features]
    ring
  have h₃ : cross (Hard.pair x y) = (x.1-y.1)*(x.2-y.2) / 4 := by
    norm_num [cross,Hard.pair,features]
    ring
  simp only [level,mul,a,b,c,mul_one,hx,hy,hc,h₁,h₂,h₃,Hard.pair_trace]
  exact pair_identity _ _ hτ

theorem pair_lower (x y : ℝ × ℝ) (hτ : 0 < τ) :
    2 ≤ level (shape hτ (Hard.pair x y)) (1,1) := by
  rw [pair_level x y hτ]
  exact le_add_of_nonneg_right (by positivity)

theorem continuous_pair_level (x : ℝ × ℝ) (hτ : 0 < τ) :
    Continuous fun y => level (shape hτ (Hard.pair x y)) (1,1) := by
  simp_rw [pair_level _ _ hτ]
  refine continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) ?_)
  intro y
  positivity

open Polynomial in
private theorem finite_pair_section (x : ℝ × ℝ) (hτ : 0 < τ) (u r : ℝ) :
    {v : ℝ | level (shape hτ (Hard.pair x (u,v))) (1,1) = r}.Finite := by
  let d := x.1 - u
  let e := C x.2 - X
  let P := (C d + e)^2 * (C (8*τ) + C 3 * (C (d^2) + e^2)) -
    C (r-2) * (C (4*τ) + C (d^2) + e^2)^2
  have eval_zero (v : ℝ) : P.eval v = 0 ↔
      (d + (x.2-v))^2 * (8*τ + 3*(d^2 + (x.2-v)^2)) =
        (r-2) * (4*τ + d^2 + (x.2-v)^2)^2 := by
    simp only [P,e,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,sub_eq_zero]
  have hn : P ≠ 0 := by
    intro h
    have he (v : ℝ) := (eval_zero v).mp (by rw [h,Polynomial.eval_zero])
    have h₀ := he (x.2+d)
    rw [show d + (x.2-(x.2+d)) = 0 by ring,zero_pow (by decide : 2 ≠ 0),zero_mul] at h₀
    have hr := (mul_eq_zero.mp h₀.symm).resolve_right (by positivity)
    have h₁ := he (x.2+d-1)
    rw [hr,zero_mul,show d + (x.2-(x.2+d-1)) = 1 by ring,one_pow,one_mul] at h₁
    exact (ne_of_gt (by positivity)) h₁
  refine (finite_setOfPred_isRoot hn).subset ?_
  intro v hv
  change level (shape hτ (Hard.pair x (u,v))) (1,1) = r at hv
  rw [pair_level x _ hτ] at hv
  exact (eval_zero v).mpr ((div_eq_iff (by positivity)).mp (eq_sub_of_add_eq' hv))

/-- For each fixed surviving point, a fresh second point avoids
every prescribed countable set of diagonal levels. -/
theorem pair_avoids (x : ℝ × ℝ) (hτ : 0 < τ) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ y ∂CurvedRidge.prior, level (shape hτ (Hard.pair x y)) (1,1) ∉ S := by
  let : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  let F := fun y => level (shape hτ (Hard.pair x y)) (1,1)
  have hm : Measurable F := (continuous_pair_level x hτ).measurable
  refine (Measure.ae_prod_iff_ae_ae (hm hS.measurableSet).compl).mpr (ae_of_all _ fun u => ?_)
  have h : {v : ℝ | F (u,v) ∈ S}.Countable :=
    (hS.biUnion (t := fun r _ => {v | F (u,v) = r})
      (fun r _ => (finite_pair_section x hτ u r).countable)).mono fun v hv =>
        mem_iUnion.mpr ⟨F (u,v),mem_iUnion.mpr ⟨hv,rfl⟩⟩
  exact measure_eq_zero_iff_ae_notMem.mp (h.measure_zero unitDraw)

end ParticleReview.Location
