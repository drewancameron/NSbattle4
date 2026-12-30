module

public import ParticleSectionMeanSquareValue

/-! # Products of scaled reports on a common labelled history

A product of at most twice the comparison order grows at most as the
population raised to that order. The bound includes the empty product,
repeated coordinates and histories with zero posterior denominator.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
open Location

variable {X : Type} [MeasurableSpace X] {z L : X → ℝ} {p k : ℕ}
    {J : ∀ n, History X n → ℕ}

def sectionProduct (π : Measure X) (z L : X → ℝ) {p k : ℕ}
    (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p)
    (J : ∀ n, History X n → ℕ) (n : ℕ) (P : History X n) :=
  ∏ a, (q (j a)).value π z L (J n P) P

theorem measurable_sectionProduct (π : Measure X) (hz : Measurable z) (hL : Measurable L)
    (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p)
    (hm : ∀ n, Measurable (J n)) (n : ℕ) :
    Measurable (sectionProduct π z L q j J n) :=
  Finset.measurable_fun_prod _ fun a _ => (q (j a)).measurable_value π hz hL (hm n)

theorem sectionProduct_through (π : Measure X) (z L : X → ℝ)
    (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p)
    {n : ℕ} {P Q : History X n} {i : ℕ} (hp : Slice.Through P Q i)
    (he : J n P = J n Q) (hi : J n P ≤ i) :
    sectionProduct π z L q j J n P = sectionProduct π z L q j J n Q := by
  unfold sectionProduct
  rw [← he]
  exact Finset.prod_congr rfl fun a _ => (q (j a)).through π z L (hp.mono hi)

theorem sectionProduct_bound (π : Measure X) (z : X → ℝ) (h0 : ∀ x, 0 ≤ L x)
    (q : Fin p → SectionCoordinate X) (j : Fin k → Fin p)
    (J : ∀ n, History X n → ℕ) {d : ℕ} (hk : k ≤ 2*d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n P, |sectionProduct π z L q j J n P| ≤ C * population n ^ d := by
  choose B hB using fun a => (q (j a)).statistic_bound z h0
  let K (a : Fin k) := |B a| + |(q (j a)).centre π L|
  have hK : 0 ≤ ∏ a, K a := Finset.prod_nonneg fun a _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨_,hK,fun n P => ?_⟩
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Real.sqrt (population n) ^ k ≤ population n ^ d := by
    refine (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hn) hk).trans_eq ?_
    rw [pow_mul,Real.sq_sqrt (zero_le_one.trans hn)]
  rw [sectionProduct,Finset.abs_prod]
  calc
    _ ≤ ∏ a, K a * Real.sqrt (population n) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => ?_
      rw [SectionCoordinate.value_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
      exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans
        (add_le_add ((hB a n _ P).trans (le_abs_self _)) le_rfl)) (Real.sqrt_nonneg _)
    _ = (∏ a, K a) * Real.sqrt (population n) ^ k := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hK

end ParticleReview.Growing
