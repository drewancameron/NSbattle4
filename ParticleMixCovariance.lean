module

public import ParticleMixStatistic
import EvidenceLikelihoodVariance
import Mathlib.Probability.Moments.Variance

/-! # A regularized covariance choice between two fixed moves

Use the fraction of regularized variance in the sum direction of two
features, compared with their sum and difference directions together.
With ridge τ/2 on both coordinates this is 1/2 + c/(τ + v₁ + v₂),
where c is the cross covariance. The survivor covariance can be singular.
Extending the trace by max(trace, 2|c|) makes the weight continuous and
strictly interior on the entire space of five raw moments. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Mix.Covariance
open Menu

variable {E : Type*} [MeasurableSpace E] {x y z : E → ℝ} {τ : ℝ}

/-- First moments, diagonal second moments and cross moment. -/
def features (x y : E → ℝ) : Fin 5 → E → ℝ :=
  ![x, y, fun u => x u ^ 2, fun u => y u ^ 2, fun u => x u * y u]

theorem measurable_features (hx : Measurable x) (hy : Measurable y) :
    ∀ i, Measurable (features x y i) := by
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hx.pow_const 2
  · exact hy.pow_const 2
  · exact hx.mul hy

omit [MeasurableSpace E] in
theorem bounded_features (bx : ∃ B : ℝ, ∀ u, |x u| ≤ B) (by' : ∃ B : ℝ, ∀ u, |y u| ≤ B) :
    ∀ i, ∃ B : ℝ, ∀ u, |features x y i u| ≤ B := by
  obtain ⟨a,ha⟩ := bx
  obtain ⟨b,hb⟩ := by'
  intro i
  fin_cases i
  · exact ⟨a,ha⟩
  · exact ⟨b,hb⟩
  · refine ⟨a^2,fun u => ?_⟩
    change |x u ^ 2| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha u) 2
  · refine ⟨b^2,fun u => ?_⟩
    change |y u ^ 2| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb u) 2
  · refine ⟨a*b,fun u => ?_⟩
    change |x u * y u| ≤ _
    rw [abs_mul]
    exact mul_le_mul (ha u) (hb u) (abs_nonneg _) ((abs_nonneg _).trans (ha u))

def cross (m : Fin 5 → ℝ) := m 4 - m 0 * m 1

def trace (m : Fin 5 → ℝ) := (m 2 - m 0 ^ 2) + (m 3 - m 1 ^ 2)

def denom (τ : ℝ) (m : Fin 5 → ℝ) := τ + max (trace m) (2 * |cross m|)

theorem cross_lt (hτ : 0 < τ) (m : Fin 5 → ℝ) : 2 * |cross m| < denom τ m :=
  (le_max_right _ _).trans_lt (lt_add_of_pos_left _ hτ)

theorem denom_pos (hτ : 0 < τ) (m : Fin 5 → ℝ) : 0 < denom τ m :=
  lt_of_le_of_lt (by positivity) (cross_lt hτ m)

theorem interior (hτ : 0 < τ) (m : Fin 5 → ℝ) :
    0 < 1/2 + cross m / denom τ m ∧ 1/2 + cross m / denom τ m < 1 := by
  have h : |cross m / denom τ m| < 1/2 := by
    rw [abs_div,abs_of_pos (denom_pos hτ m),div_lt_iff₀ (denom_pos hτ m)]
    linarith only [cross_lt hτ m]
  constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2]

/-- No matrix inverse or positive definiteness check is needed. -/
def weight (hτ : 0 < τ) (m : Fin 5 → ℝ) : Weight :=
  ⟨1/2 + cross m / denom τ m,(interior hτ m).1.le,(interior hτ m).2.le⟩

theorem continuous_weight (hτ : 0 < τ) : Continuous (weight hτ) := by
  have hc : Continuous cross := by unfold cross; fun_prop
  have hd : Continuous (denom τ) := by unfold denom trace cross; fun_prop
  exact (continuous_const.add (hc.div hd (fun m => (denom_pos hτ m).ne'))).subtype_mk _

theorem weight_interior (hτ : 0 < τ) (m : Fin 5 → ℝ) :
    0 < (weight hτ m : ℝ) ∧ (weight hτ m : ℝ) < 1 := interior hτ m

theorem weight_half_iff (hτ : 0 < τ) (m : Fin 5 → ℝ) :
    (weight hτ m : ℝ) = 1/2 ↔ cross m = 0 := by
  simp [weight,div_eq_zero_iff,(denom_pos hτ m).ne']

theorem weight_gt_half_iff (hτ : 0 < τ) (m : Fin 5 → ℝ) :
    1/2 < (weight hτ m : ℝ) ↔ 0 < cross m := by
  simp [weight,lt_div_iff₀ (denom_pos hτ m)]

variable {n : ℕ}

/-- Cross covariance of the two features on the surviving labels. -/
def physicalCov (z x y : E → ℝ) (X : Label n → E) (o : OrderCode n) :=
  physicalMean z (fun u => x u * y u) X o - physicalMean z x X o * physicalMean z y X o

omit [MeasurableSpace E] in
private theorem spread_nonneg (z x : E → ℝ) (X : Label n → E) (o : OrderCode n) :
    0 ≤ physicalSpread z x X o := by
  let a := fun j : Fin (n+1) => x (X ((victimRank z X o).succAbove j))
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => 1)
  simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  push_cast at h
  have hn : (0:ℝ) < n+1 := by positivity
  change 0 ≤ (∑ i, a i ^ 2) / (n+1:ℝ) - ((∑ i, a i) / (n+1:ℝ)) ^ 2
  rw [sub_nonneg,div_pow,div_le_div_iff₀ (by positivity) hn]
  nlinarith only [mul_le_mul_of_nonneg_right h hn.le]

omit [MeasurableSpace E] in
/-- The extension by max is inactive on every cloud. The two inequalities
are nonnegativity of the variances in the sum and difference directions. -/
theorem physicalCov_bound (z x y : E → ℝ) (X : Label n → E) (o : OrderCode n) :
    2 * |physicalCov z x y X o| ≤ physicalSpread z x X o + physicalSpread z y X o := by
  have h₁ := spread_nonneg z (fun u => x u + y u) X o
  have h₂ := spread_nonneg z (fun u => x u - y u) X o
  rw [← abs_two (α := ℝ),← abs_mul,abs_le]
  simp only [physicalSpread, physicalMean, physicalCov, add_sq, sub_sq, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

/-- The fitted weight in terms of the empirical covariance entries,
using the divisor N−1 and all survivors of the current deletion. -/
theorem fit_apply (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (hτ : 0 < τ) (n k : ℕ) (X : Label n → E) (o : OrderCode n) :
    ((Mix.fit z hz (features x y) (measurable_features hx hy)
      (weight hτ) (continuous_weight hτ)).c n k X o : ℝ) =
      1/2 + physicalCov z x y X o /
        (τ + (physicalSpread z x X o + physicalSpread z y X o)) := by
  change 1/2 + physicalCov z x y X o /
    (τ + max (physicalSpread z x X o + physicalSpread z y X o) (2 * |physicalCov z x y X o|)) = _
  rw [max_eq_left (physicalCov_bound z x y X o)]

/-- If the first coordinate is constant on the surviving labels the two moves
are equally likely. The deleted point can have any value. -/
theorem fit_constant (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (hτ : 0 < τ) (n k : ℕ) (X : Label n → E) (o : OrderCode n) {a : ℝ}
    (hc : ∀ j, x (X ((victimRank z X o).succAbove j)) = a) :
    ((Mix.fit z hz (features x y) (measurable_features hx hy)
      (weight hτ) (continuous_weight hτ)).c n k X o : ℝ) = 1/2 := by
  have h : physicalCov z x y X o = 0 := by
    simp only [physicalCov,physicalMean,hc,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [fit_apply hz hx hy hτ,h,zero_div,add_zero]

/-- If the second coordinate is constant on the surviving labels the two moves
are equally likely. The deleted point can have any value. -/
theorem fit_constant_right (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (hτ : 0 < τ) (n k : ℕ) (X : Label n → E) (o : OrderCode n) {a : ℝ}
    (hc : ∀ j, y (X ((victimRank z X o).succAbove j)) = a) :
    ((Mix.fit z hz (features x y) (measurable_features hx hy)
      (weight hτ) (continuous_weight hτ)).c n k X o : ℝ) = 1/2 := by
  have h : physicalCov z x y X o = 0 := by
    simp only [physicalCov,physicalMean,hc,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [fit_apply hz hx hy hτ,h,zero_div,add_zero]

/-- Cross covariance of the corresponding strict cut. -/
def cutCov (π : Measure E) (z x y : E → ℝ) (s : ℝ) :=
  cutMean π z (fun u => x u * y u) s - cutMean π z x s * cutMean π z y s

theorem value_apply (π : Measure E) (z x y : E → ℝ) (hτ : 0 < τ) (s : ℝ) :
    (Mix.value π z (features x y) (weight hτ) s : ℝ) =
      1/2 + cutCov π z x y s /
        (τ + max (spreadAt π z x s + spreadAt π z y s) (2 * |cutCov π z x y s|)) := rfl

variable {d : ℕ} {M : Model d} {π : Measure E} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K)

include D in
/-- At nonnegative time the strict cut has its prescribed mass. The
covariance bound is valid also when one or both variances vanish. -/
theorem cutCov_bound_L2 (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    {s : ℝ} (hs : 0 ≤ s) :
    2 * |cutCov π z x y s| ≤ spreadAt π z x s + spreadAt π z y s := by
  let := trimmedLaw_probability M hs
  have hz : Measurable z := D.rank_eq false ▸ (D.presentation false).measurable_rank
  have hcut {u : E → ℝ} (hu : Measurable u) :
      cutMean π z u s = ∫ t, (u ∘ D.encode) t ∂trimmedLaw M s :=
    ((integral_trimmedLaw M s _).trans (D.fluidLiveMean_eq_cutMean hz hu s)).symm
  have he : MeasurePreserving D.encode M.prior π := ⟨D.measurable_encode,D.map_prior⟩
  have hm {u : E → ℝ} (bu : MemLp u 2 π) : MemLp (u ∘ D.encode) 2 (trimmedLaw M s) :=
    ((bu.comp_measurePreserving he).restrict _).smul_measure ENNReal.ofReal_ne_top
  have h₁ := hm bx
  have h₂ := hm by'
  have hp := variance_nonneg ((x ∘ D.encode) + (y ∘ D.encode)) (trimmedLaw M s)
  have hn := variance_nonneg ((x ∘ D.encode) - (y ∘ D.encode)) (trimmedLaw M s)
  rw [variance_add h₁ h₂] at hp
  rw [variance_sub h₁ h₂] at hn
  have h : 2 * |covariance (x ∘ D.encode) (y ∘ D.encode) (trimmedLaw M s)| ≤
      variance (x ∘ D.encode) (trimmedLaw M s) + variance (y ∘ D.encode) (trimmedLaw M s) := by
    rw [← abs_two (α := ℝ),← abs_mul,abs_le]
    constructor <;> linarith only [hp,hn]
  rw [covariance_eq_sub h₁ h₂,variance_eq_sub h₁,variance_eq_sub h₂] at h
  unfold cutCov spreadAt
  rw [hcut (u := fun t => x t * y t) (hx.mul hy),hcut hx,hcut hy,
    hcut (u := fun t => x t ^ 2) (hx.pow_const 2),hcut (u := fun t => y t ^ 2) (hy.pow_const 2)]
  exact h

include D in
/-- The comparator uses the identical regularization on population moments. -/
theorem value_eq_L2 (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s) :
    (Mix.value π z (features x y) (weight hτ) s : ℝ) =
      1/2 + cutCov π z x y s / (τ + (spreadAt π z x s + spreadAt π z y s)) := by
  rw [value_apply,max_eq_left (cutCov_bound_L2 D hx hy bx by' hs)]

include D in
theorem cutCov_bound (hx : Measurable x) (hy : Measurable y)
    (bx : ∃ B : ℝ, ∀ u, |x u| ≤ B) (by' : ∃ B : ℝ, ∀ u, |y u| ≤ B)
    {s : ℝ} (hs : 0 ≤ s) :
    2 * |cutCov π z x y s| ≤ spreadAt π z x s + spreadAt π z y s := by
  have : IsProbabilityMeasure π := by
    rw [← D.map_prior]
    exact (Measure.isProbabilityMeasure_map_iff D.measurable_encode.aemeasurable).mpr inferInstance
  exact cutCov_bound_L2 D hx hy
    (MemLp.of_bound hx.aestronglyMeasurable _ (ae_of_all _ bx.choose_spec))
    (MemLp.of_bound hy.aestronglyMeasurable _ (ae_of_all _ by'.choose_spec)) hs

include D in
theorem value_eq (hx : Measurable x) (hy : Measurable y)
    (bx : ∃ B : ℝ, ∀ u, |x u| ≤ B) (by' : ∃ B : ℝ, ∀ u, |y u| ≤ B)
    (hτ : 0 < τ) {s : ℝ} (hs : 0 ≤ s) :
    (Mix.value π z (features x y) (weight hτ) s : ℝ) =
      1/2 + cutCov π z x y s / (τ + (spreadAt π z x s + spreadAt π z y s)) := by
  rw [value_apply,max_eq_left (cutCov_bound D hx hy bx by' hs)]

end ParticleReview.Mix.Covariance
