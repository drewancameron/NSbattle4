module

public import Challenge
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # An inverse moment of the initial average score

For iid uniform scores, AM–GM gives a product bound with exponent
−8/N on each score. Its expectation is (1−8/N)⁻ᴺ, bounded by exp 16
for populations at least sixteen.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling

namespace ParticleReview.Intrinsic

private theorem inverse_amgm (n : ℕ) (z : Label n → ℝ) (hz : ∀ i, 0 < z i) :
    0 < (∑ i, z i) / population n ∧
    (((∑ i, z i) / population n)⁻¹)^8 ≤ ∏ i, z i ^ (-(8 / population n)) := by
  have hn : 0 < population n := by unfold population; positivity
  have hs : ∑ _i : Label n, (1 / population n) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      show (Fintype.card (Label n) : ℝ) = population n by simp [Label,population]]
    field_simp
  have hm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / population n)
    z (fun _ _ => by positivity) hs (fun i _ => (hz i).le)
  rw [← Finset.mul_sum,one_div,← div_eq_inv_mul] at hm
  have hp : 0 < ∏ i, z i ^ (population n)⁻¹ :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hz i) _
  refine ⟨hp.trans_le hm,(pow_le_pow_left₀ (inv_nonneg.mpr (hp.trans_le hm).le)
    (inv_anti₀ hp hm) 8).trans_eq ?_⟩
  rw [inv_pow,← Finset.prod_pow,← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_neg (hz i).le,← Real.rpow_mul_natCast (hz i).le]
  norm_num
  ring_nf

private theorem inverse_exp_bound (n : ℕ) (hn : 16 ≤ population n) :
    0 < (1 / (1 - 8 / population n)) ^ Fintype.card (Label n) ∧
    (1 / (1 - 8 / population n)) ^ Fintype.card (Label n) ≤ Real.exp 16 := by
  have hp : 0 < population n := by linarith
  have h8 : 8 / population n ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have hd : 0 < 1 - 8 / population n := by linarith
  have he : 1 / (1 - 8 / population n) ≤ 16 / population n + 1 := by
    rw [div_le_iff₀ hd]
    have ht := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 16 / population n by positivity)
    simp only [div_eq_mul_inv] at ht ⊢
    linarith
  refine ⟨by positivity,(pow_le_pow_left₀ (by positivity) (he.trans (Real.add_one_le_exp _))
    (Fintype.card (Label n))).trans_eq ?_⟩
  rw [← Real.exp_nat_mul,show (Fintype.card (Label n) : ℝ) = population n by simp [Label,population],
    mul_div_cancel₀ _ hp.ne']

variable {E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π] {L : E → ℝ}

theorem inverse_eighth (hL : Measurable L) (hu : π.map L = unitDraw) (n : ℕ)
    (hn : 16 ≤ population n) :
    let P := Measure.pi fun _ : Label n => π
    let X := fun x : Label n → E => (((∑ i, L (x i)) / population n)⁻¹)^8
    (∀ᵐ x ∂P, 0 < (∑ i, L (x i)) / population n) ∧ Integrable X P ∧
      (∫ x, X x ∂P) ≤ Real.exp 16 := by
  intro P X
  let g (x : E) := L x ^ (-(8 / population n))
  let Y (x : Label n → E) := ∏ i, g (x i)
  have hp : 0 < population n := by linarith
  have h8 : 8 / population n < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hi : (∫ x, g x ∂π) = 1 / (1 - 8 / population n) := by
    unfold g
    rw [← integral_map hL.aemeasurable (f := fun t : ℝ => t ^ (-(8 / population n)))
      (by fun_prop),hu,unitDraw,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,integral_rpow (.inl (by linarith)),
      Real.zero_rpow (by linarith),Real.one_rpow,sub_zero,neg_add_eq_sub]
  have he : (∫ x, Y x ∂P) = (1 / (1 - 8 / population n)) ^ Fintype.card (Label n) := by
    rw [← hi]
    exact integral_fintype_prod_eq_pow g
  have hb := inverse_exp_bound n hn
  have hy : Integrable Y P := by
    by_contra h
    exact (hb.1.trans_eq he.symm).ne' (integral_undef h)
  have hpos : ∀ᵐ x ∂π, 0 < L x := by
    have h : MeasurePreserving L π unitDraw := ⟨hL,hu⟩
    exact h.quasiMeasurePreserving.ae (show ∀ᵐ t ∂unitDraw, 0 < t from
      (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ht.1)
  have hall : ∀ᵐ x ∂P, ∀ i, 0 < L (x i) :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Label n => π) i).quasiMeasurePreserving.ae hpos
  have hdom : ∀ᵐ x ∂P, X x ≤ Y x :=
    hall.mono fun x hx => (inverse_amgm n (fun i => L (x i)) hx).2
  have hx : Integrable X P := by
    refine hy.mono' (show Measurable X by unfold X; fun_prop).aestronglyMeasurable ?_
    filter_upwards [hdom] with x h
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ X x by unfold X; positivity)]
  exact ⟨hall.mono fun x hz => (inverse_amgm n (fun i => L (x i)) hz).1,hx,
    (integral_mono_ae hx hy hdom).trans (he.trans_le hb.2)⟩

end ParticleReview.Intrinsic
