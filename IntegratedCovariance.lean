module

public import Challenge
import Mathlib.Probability.Independence.Basic

/-! # Positivity of integrated covariance kernels used for the diagonal in G5.60 -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NestedSampling
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → X → ℝ}

private theorem integral_integral_nonneg_probability [IsProbabilityMeasure μ]
    (hmeas : Measurable (Function.uncurry K)) (hb : ∃ B, ∀ x y, |K x y| ≤ B)
    (hpsd : ∀ n : ℕ, ∀ x : Fin n → X, ∀ a : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, a i * a j * K (x i) (x j)) :
    0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
  obtain ⟨B, hb⟩ := hb
  let D := ∫ x, K x x ∂μ
  let I := ∫ x, ∫ y, K x y ∂μ ∂μ
  have hK : Integrable (Function.uncurry K) (μ.prod μ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable B
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb p.1 p.2))
  by_contra! hneg
  change I < 0 at hneg
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (-I))
  let P := Measure.pi (fun _ : Fin (n + 1) => μ)
  let Y := fun (i : Fin (n + 1)) (x : Fin (n + 1) → X) => x i
  have hy (i) : Measurable (Y i) := measurable_pi_apply _
  have hm (i) : P.map (Y i) = μ := (measurePreserving_eval (fun _ => μ) i).map_eq
  have hi : iIndepFun Y P := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hpair (i j) : Measurable (fun x => (Y i x, Y j x)) := (hy i).prodMk (hy j)
  have hint (i j) : Integrable (fun x => K (Y i x) (Y j x)) P :=
    Integrable.of_bound (hmeas.comp (hpair i j)).aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb _ _))
  have hval (i j) : (∫ x, K (Y i x) (Y j x) ∂P) =
      (if i = j then D - I else 0) + I := by
    split
    · next h =>
        subst j
        have hd : Measurable (fun x => K x x) := hmeas.comp (measurable_id.prodMk measurable_id)
        rw [sub_add_cancel]
        unfold D
        exact (integral_map (hy i).aemeasurable hd.aestronglyMeasurable).symm.trans
          (by rw [hm])
    · next h =>
        rw [zero_add]
        have he := (hi.indepFun h).map_prod_eq_prod_map_map (hy i).aemeasurable (hy j).aemeasurable
        rw [hm, hm] at he
        exact (integral_map (hpair i j).aemeasurable hmeas.aestronglyMeasurable).symm.trans
          (by rw [he]; exact integral_prod _ hK)
  have hrow (i) : (∫ x, ∑ j, K (Y i x) (Y j x) ∂P) = D + n * I := by
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    simp only [hval, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hsum : 0 ≤ ∫ x, ∑ i, ∑ j, K (Y i x) (Y j x) ∂P :=
    integral_nonneg (fun x => by simpa [Y] using hpsd (n + 1) x (fun _ => 1))
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)] at hsum
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlt : D + n * I < 0 := by linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hn]
  exact (mul_neg_of_pos_of_neg (by positivity) hlt).not_ge hsum

/-- The covariance of an integrated field is nonnegative. The measure need
not have unit mass, and the kernel is only required to be bounded and measurable. -/
theorem integral_integral_nonneg_of_psd [IsFiniteMeasure μ]
    (hmeas : Measurable (Function.uncurry K)) (hb : ∃ B, ∀ x y, |K x y| ≤ B)
    (hpsd : ∀ n : ℕ, ∀ x : Fin n → X, ∀ a : Fin n → ℝ,
      0 ≤ ∑ i, ∑ j, a i * a j * K (x i) (x j)) :
    0 ≤ ∫ x, ∫ y, K x y ∂μ ∂μ := by
  by_cases h : μ = 0
  · simp [h]
  let : NeZero μ := ⟨h⟩
  have hp := integral_integral_nonneg_probability (μ := (μ univ)⁻¹ • μ) hmeas hb hpsd
  simp only [integral_smul_measure, smul_eq_mul, integral_const_mul] at hp
  have hpos : 0 < ((μ univ)⁻¹).toReal := by
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _))
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hp hpos) hpos

end NestedSampling
