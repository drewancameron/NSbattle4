module

public import Challenge
import all ParticleIntrinsicInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Controlling the inverse evidence by a product of small negative powers

Use two groups of N factors, the initial points and the first N births.
At exponent minus eight over N each group costs at most exp 16. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Intrinsic

theorem negative_cost {E : Type*} [MeasurableSpace E] {π : Measure E} {L : E → ℝ}
    (hL : Measurable L) (hu : π.map L = unitDraw) (n : ℕ) (hn : 16 ≤ population n) :
    let g := fun x => L x ^ (-(8 / population n))
    let c := 1 / (1 - 8 / population n)
    0 < c ∧ Integrable g π ∧ (∫ x, g x ∂π) = c ∧ c ^ (n+2) ≤ Real.exp 16 := by
  intro g c
  have hp : 0 < population n := by linarith
  have h8 : 8 / population n < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hc : 0 < c := one_div_pos.mpr (sub_pos.mpr h8)
  have hi : (∫ x, g x ∂π) = c := by
    unfold g c
    rw [← integral_map hL.aemeasurable (f := fun t : ℝ => t ^ (-(8 / population n)))
      (by fun_prop),hu,unitDraw,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl (by linarith)),
      Real.zero_rpow (by linarith),Real.one_rpow,sub_zero,neg_add_eq_sub]
  refine ⟨hc,?_,hi,?_⟩
  · by_contra h
    exact (hc.trans_eq hi.symm).ne' (integral_undef h)
  · simpa only [Label,Fintype.card_fin,c] using (inverse_exp_bound n hn).2

theorem geometric_inverse (n : ℕ) (x : Label n → ℝ) (y : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) {D : ℝ}
    (hd : r 1 * (((∏ i, x i) * ∏ i ∈ Finset.range (n+2), y i) ^ (1 / population n)) ≤ D) :
    0 < D ∧ D⁻¹ ^ 8 ≤ (r 1)⁻¹ ^ 8 *
      ((∏ i, x i ^ (-(8 / population n))) *
        ∏ i ∈ Finset.range (n+2), y i ^ (-(8 / population n))) := by
  have h₁ : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have h₂ : 0 < ∏ i ∈ Finset.range (n+2), y i := Finset.prod_pos fun i _ => hy i
  have h := mul_pos h₁ h₂
  have hr : 0 < r 1 := Real.exp_pos _
  have hp := mul_pos hr (Real.rpow_pos_of_pos h (1 / population n))
  refine ⟨hp.trans_le hd,(pow_le_pow_left₀ (inv_nonneg.mpr (hp.trans_le hd).le)
    (inv_anti₀ hp hd) 8).trans_eq ?_⟩
  rw [Real.finsetProd_rpow _ x (fun i _ => (hx i).le),
    Real.finsetProd_rpow _ y (fun i _ => (hy i).le),← Real.mul_rpow h₁.le h₂.le,
    mul_inv, mul_pow, inv_pow, inv_pow, ← Real.rpow_mul_natCast h.le,Real.rpow_neg h.le]
  norm_num
  ring_nf
  exact Or.inl trivial

end ParticleReview.Intrinsic
