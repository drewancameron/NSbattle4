module

public import ParticleWeightedPower
public import ParticleIntrinsicSequence

/-! # Signed cylinder powers on the sequence product

A nonempty cylinder with prescribed fair signs and its complement both
have positive mass. Independence of the radius gives two unbounded tails
for the likelihood-weighted mark. A singleton cylinder centres it exactly.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Intrinsic

open scoped Classical
variable (s : Finset ℕ) (w : ℕ → ℝ) {γ : ℝ}

def cylinderSign (y : ℕ → ℝ) : ℝ := if y ∈ cylinder s w then 1 else -1

theorem measurable_cylinderSign : Measurable (cylinderSign s w) :=
  Measurable.ite (measurableSet_cylinder s w) measurable_const measurable_const

theorem abs_cylinderSign (y : ℕ → ℝ) : |cylinderSign s w y| = 1 := by
  unfold cylinderSign
  split <;> norm_num

theorem cylinderSign_mean (hw : ∀ i, w i = -1 ∨ w i = 1) :
    (∫ y, cylinderSign s w y ∂signs) = 2 * (1/2)^s.card - 1 := by
  have he : cylinderSign s w = fun y =>
      (cylinder s w).indicator (fun _ => (2:ℝ)) y - 1 := by
    ext y
    by_cases hy : y ∈ cylinder s w <;> norm_num [cylinderSign,hy]
  have hm := measurableSet_cylinder s w
  rw [he,integral_sub ((integrable_const _).indicator hm) (integrable_const _),
    integral_indicator_const _ hm,signs_mass s w hw,smul_eq_mul,integral_const,
    probReal_univ,one_smul,mul_comm]

theorem cylinderSign_singleton_mean (i : ℕ) (hw : ∀ j, w j = -1 ∨ w j = 1) :
    (∫ y, cylinderSign {i} w y ∂signs) = 0 := by
  rw [cylinderSign_mean _ w hw,Finset.card_singleton]
  norm_num

theorem weighted_power_cylinder_abs (γ : ℝ) (x : ℝ × (ℕ → ℝ)) :
    |up x * (power γ x * cylinderSign s w x.2)| = up x * power γ x := by
  rw [abs_mul,abs_mul,abs_cylinderSign,mul_one,abs_of_nonneg (up_mem x).1,
    abs_of_nonneg (power_nonneg γ x)]

theorem weighted_power_cylinder_tail (hγ : 0 < γ) (B : ℝ) :
    0 < (prior signs) {x | B < |up x * (power γ x * cylinderSign s w x.2)|} := by
  simp_rw [weighted_power_cylinder_abs]
  exact weighted_power_tail signs hγ B

theorem weighted_power_cylinder_sq_iff (hγ : 0 < γ) :
    Integrable (fun x => (up x * (power γ x * cylinderSign s w x.2)) ^ 2)
      (prior signs) ↔ γ < 1/2 := by
  simp_rw [← sq_abs (up _ * (power γ _ * cylinderSign s w _)),weighted_power_cylinder_abs]
  exact weighted_power_sq_iff signs hγ

/-- A sign pattern on a nonempty coordinate set gives both tails,
even for a cylinder with arbitrarily small positive mass. -/
theorem weighted_power_cylinder_tails (hs : s.Nonempty) (hw : ∀ i, w i = -1 ∨ w i = 1)
    (hγ : 0 < γ) (B : ℝ) :
    0 < (prior signs) {x | B < up x * (power γ x * cylinderSign s w x.2)} ∧
    0 < (prior signs) {x | up x * (power γ x * cylinderSign s w x.2) < -B} := by
  let A := {t : ℝ | B < (1 - 1 / (1 + max 0 t)) * (max 0 t) ^ γ}
  have hA : 0 < radial A := by
    have he : {x : ℝ × (ℕ → ℝ) | B < up x * power γ x} = A ×ˢ univ := by
      ext x
      exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
    have hp := weighted_power_tail signs hγ B
    rwa [he,prior,Measure.prod_prod,measure_univ,mul_one] at hp
  have hp : 0 < signs.real (cylinder s w) := by rw [signs_mass s w hw]; positivity
  have hn : 0 < signs.real (cylinder s w)ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_cylinder s w),signs_mass s w hw]
    exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num)
      (Finset.card_pos.mpr hs).ne')
  constructor
  · refine lt_of_lt_of_le (a := 0) (b := (prior signs) (A ×ˢ cylinder s w)) ?_
      (measure_mono ?_)
    · rw [prior,Measure.prod_prod]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hA.ne' (ENNReal.toReal_pos_iff.mp hp).1.ne')
    intro x hx
    change B < up x * (power γ x * cylinderSign s w x.2)
    rw [cylinderSign,ite_eq_left hx.2,mul_one]
    exact hx.1
  · refine lt_of_lt_of_le (a := 0) (b := (prior signs) (A ×ˢ (cylinder s w)ᶜ)) ?_
      (measure_mono ?_)
    · rw [prior,Measure.prod_prod]
      exact pos_iff_ne_zero.mpr (mul_ne_zero hA.ne' (ENNReal.toReal_pos_iff.mp hn).1.ne')
    intro x hx
    change up x * (power γ x * cylinderSign s w x.2) < -B
    rw [cylinderSign,ite_eq_right hx.2,mul_neg_one,mul_neg,neg_lt_neg_iff]
    exact hx.1

theorem weighted_power_cylinder_mean (hw : ∀ i, w i = -1 ∨ w i = 1)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    Integrable (fun x => up x * (power γ x * cylinderSign s w x.2)) (prior signs) ∧
    (∫ x, up x * (power γ x * cylinderSign s w x.2) ∂prior signs) =
      (∫ x, up x * power γ x ∂prior signs) * (2 * (1/2)^s.card - 1) := by
  let f := fun t : ℝ => (1 - 1 / (1 + max 0 t)) * (max 0 t) ^ γ
  simp_rw [← mul_assoc (up _) (power γ _)]
  refine ⟨(weighted_power_moments signs hγ).1.mul_bdd
    ((measurable_cylinderSign s w).comp measurable_snd).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun x => ?_),?_⟩
  · rw [Real.norm_eq_abs,abs_cylinderSign]
  change (∫ x, f x.1 * cylinderSign s w x.2 ∂radial.prod signs) =
    (∫ x, f x.1 ∂radial.prod signs) * _
  rw [integral_prod_mul f (cylinderSign s w),integral_fun_fst f,probReal_univ,
    one_smul,cylinderSign_mean s w hw]

/-- Away from rank zero the mark has an explicit finite envelope. -/
theorem weighted_power_local (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ t : ℝ, c ≤ 1 / (1 + max 0 t) →
      |(1 - 1 / (1 + max 0 t)) * (max 0 t) ^ γ| ≤ B := by
  refine ⟨(1/c) ^ γ,fun t ht => ?_⟩
  have h0 : 0 ≤ max 0 t := le_max_left _ _
  have ht' : max 0 t ≤ 1/c := by
    rw [le_div_iff₀ hc]
    rw [le_div_iff₀ (by positivity : 0 < 1 + max 0 t)] at ht
    linarith
  change |up (t,()) * (max 0 t) ^ γ| ≤ _
  rw [abs_mul,abs_of_nonneg (up_mem _).1,abs_of_nonneg (Real.rpow_nonneg h0 γ)]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg h0 γ) (up_mem _).2.le).trans
    (Real.rpow_le_rpow h0 ht' hγ.le)

end ParticleReview.Intrinsic
