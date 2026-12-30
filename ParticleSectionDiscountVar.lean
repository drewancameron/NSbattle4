module

public import ParticleSectionQuadrature
import all ParticleSectionQuadrature
import all ParticleSectionCenter

/-! # Discounted variance of the weighted martingale part

The exact total weights birth `j+1` by the remaining volume. The squared
weight is `exp (-2 (j+1) / N)`, which varies by at most `2 / N` on a
cell. Together with the quadrature for the conditional variance this
gives an explicit `O(1/N)` error for the discounted variance integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z f : X → ℝ} {H : ℝ}

def discountVariance (π : Measure X) (z : X → ℝ) (H : ℝ) (f : X → ℝ) :=
  ∫ s in (0:ℝ)..H, Real.exp (-2*s) * sectionVarAt π z f s

theorem sectionVar_const_mul (π : Measure X) (z f : X → ℝ) (n j : ℕ) (w : ℝ) :
    sectionVar π z n j (fun x => w * f x) = w ^ 2 * sectionVar π z n j f := by
  unfold sectionVar inflow
  simp only [mul_pow]
  rw [integral_const_mul, integral_const_mul]
  ring

private theorem weight_sq (n j : ℕ) :
    remainingWeight n (j+1) ^ 2 = Real.exp (-2 * (((j+1 : ℕ) : ℝ) / population n)) := by
  rw [remainingWeight, sq, ← Real.exp_add]
  congr 1
  unfold population
  ring

private theorem discount_continuous (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ContinuousOn (fun s => Real.exp (-2*s) * sectionVarAt π z f s) (Ici 0) := by
  have h : Continuous fun s : ℝ => Real.exp (-2*s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact h.continuousOn.mul (sectionVarAt_continuous hz hu hf hb)

private theorem cell_change (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    {n k : ℕ} (hk : k < NestedSampling.completed n H) {s : ℝ}
    (hs : s ∈ Ioc ((k:ℝ) / population n) (((k+1 : ℕ):ℝ) / population n)) :
    |remainingWeight n (k+1) ^ 2 * sectionVar π z n k f -
      Real.exp (-2*s) * sectionVarAt π z f s| ≤ (6 * (H+1) + 2) / population n := by
  have hn := pop_pos n
  have ht : (0:ℝ) ≤ k / population n := div_nonneg (Nat.cast_nonneg _) hn.le
  have he : ((k+1 : ℕ):ℝ) / population n - k / population n = 1 / population n := by
    rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  have hslow := slow_gap hH hk.le
  have hs0 : 0 ≤ s := ht.trans hs.1.le
  have hvm := sectionVar_mem hz hu hf hb n k
  have hvV : |sectionVar π z n k f - sectionVarAt π z f s| ≤ 6 * (s - slow n k) := by
    rw [sectionVar_slow]
    exact var_change hz hu hf hb (slow_nonneg n k) ((sub_nonneg.mp hslow.1).trans hs.1.le)
  rw [weight_sq]
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = ((k+1 : ℕ):ℝ) / population n := ⟨_, rfl⟩
  rw [← ht'] at hs he ⊢
  have hd : 0 ≤ t' - s := sub_nonneg.mpr hs.2
  have hd' : t' - s ≤ 1 / population n := by linarith [hs.1]
  have hb0 : 0 < Real.exp (-2*s) := Real.exp_pos _
  have hb1 : Real.exp (-2*s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hab : Real.exp (-2*t') = Real.exp (-2*s) * Real.exp (-(2*(t'-s))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : 1 - 2*(t'-s) ≤ Real.exp (-(2*(t'-s))) := by
    linarith [Real.add_one_le_exp (-(2*(t'-s)))]
  have h1' : Real.exp (-(2*(t'-s))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlo : Real.exp (-2*s) * (1 - 2*(t'-s)) ≤ Real.exp (-2*t') := by
    rw [hab]
    exact mul_le_mul_of_nonneg_left h1 hb0.le
  have hhi : Real.exp (-2*t') ≤ Real.exp (-2*s) := by
    rw [hab]
    exact mul_le_of_le_one_right hb0.le h1'
  have hbd := mul_le_mul_of_nonneg_right hb1 hd
  have ha : |Real.exp (-2*t') - Real.exp (-2*s)| ≤ 2 * (1 / population n) := by
    rw [abs_le]
    constructor <;> linarith
  have hsl : s - slow n k ≤ H / population n + 1 / population n := by
    linarith [hslow.2, hs.2]
  have e : (6 * (H+1) + 2) / population n =
      2 * (1 / population n) + 6 * (H / population n + 1 / population n) := by ring
  have key : Real.exp (-2*t') * sectionVar π z n k f -
      Real.exp (-2*s) * sectionVarAt π z f s =
      (Real.exp (-2*t') - Real.exp (-2*s)) * sectionVar π z n k f +
        Real.exp (-2*s) * (sectionVar π z n k f - sectionVarAt π z f s) := by ring
  rw [key, e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hvm.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hvm.2).trans ha
  · rw [abs_mul, abs_of_pos hb0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans (hvV.trans (by linarith))

/-- Explicit quadrature error for the discounted conditional variance. -/
theorem sectionDiscountVar_gap (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (n : ℕ) :
    |(∑ j ∈ Finset.range (NestedSampling.completed n H),
        sectionVar π z n j (fun x => remainingWeight n (j+1) * f x)) / population n -
      discountVariance π z H f| ≤ ((6 * (H+1) + 2) * H + 1) / population n := by
  let k := NestedSampling.completed n H
  let t (i : ℕ) : ℝ := i / population n
  let G (s : ℝ) := Real.exp (-2*s) * sectionVarAt π z f s
  let η := (6 * (H+1) + 2) / population n
  have hn := pop_pos n
  have ht (i : ℕ) : 0 ≤ t i := div_nonneg (Nat.cast_nonneg _) hn.le
  have he (i : ℕ) : t (i+1) - t i = 1 / population n := by
    unfold t
    rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  have hm (i : ℕ) : t i ≤ t (i+1) := sub_nonneg.mp ((he i).symm ▸ (one_div_pos.mpr hn).le)
  have htH : t k ≤ H := mesh_le hH le_rfl
  have hgap : H - k / population n ≤ 1 / population n := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, mul_comm H, add_comm]
    exact (Nat.lt_floor_add_one _).le
  have hc : ContinuousOn G (Ici 0) := discount_continuous hz hu hf hb
  have hG (s : ℝ) (hs : 0 ≤ s) : ‖Real.exp (-2*s) * sectionVarAt π z f s‖ ≤ 1 := by
    obtain ⟨hl,hr⟩ := sectionVarAt_mem hz hu hf hb hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hl)]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) hr hl zero_le_one).trans_eq
      (one_mul 1)
  have hi (i : ℕ) (_ : i < k) : IntervalIntegrable G volume (t i) (t (i+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hm i) (hc.mono fun _ hx => (ht i).trans hx.1)
  have h1 : IntervalIntegrable G volume 0 (t k) :=
    ContinuousOn.intervalIntegrable_of_Icc (ht k) (hc.mono fun _ hx => hx.1)
  have h2 : IntervalIntegrable G volume (t k) H :=
    ContinuousOn.intervalIntegrable_of_Icc htH (hc.mono fun _ hx => (ht k).trans hx.1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show t 0 = 0 by simp [t]] at hsum
  have hcells : |(∑ j ∈ Finset.range k,
        sectionVar π z n j (fun x => remainingWeight n (j+1) * f x)) / population n -
      ∫ s in (0:ℝ)..t k, G s| ≤ η * H := by
    rw [← hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range k, η * (1 / population n) := by
        apply Finset.sum_le_sum
        intro i hi'
        have hik := Finset.mem_range.mp hi'
        rw [sectionVar_const_mul]
        have hc' : remainingWeight n (i+1) ^ 2 * sectionVar π z n i f / population n =
            ∫ _s in t i..t (i+1), remainingWeight n (i+1) ^ 2 * sectionVar π z n i f := by
          rw [intervalIntegral.integral_const, smul_eq_mul, he]
          ring
        rw [hc', ← intervalIntegral.integral_sub intervalIntegrable_const (hi i hik),
          ← Real.norm_eq_abs]
        apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_).trans_eq
        · rw [he, abs_of_pos (one_div_pos.mpr hn)]
        intro s hs
        rw [uIoc_of_le (hm i)] at hs
        rw [Real.norm_eq_abs]
        exact cell_change hz hu hf hb hH hik hs
      _ = η * t k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold t; ring
      _ ≤ η * H := mul_le_mul_of_nonneg_left htH (by unfold η; positivity)
  have htail : |∫ s in t k..H, G s| ≤ 1 / population n := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
    · intro s hs
      rw [uIoc_of_le htH] at hs
      exact hG s ((ht k).trans hs.1.le)
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr htH)]
    exact hgap
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [discountVariance]
  change |_ - ∫ s in (0:ℝ)..H, G s| ≤ _
  rw [← hsplit, ← sub_sub]
  exact ((abs_sub _ _).trans (add_le_add hcells htail)).trans_eq (by unfold η; ring)

/-- The normalised sum of conditional variances of the weighted
increments converges to the discounted variance integral. -/
theorem sectionDiscountVar_sum (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (fun x => remainingWeight n (j+1) * f x)) / population n) atTop
        (𝓝 (discountVariance π z H f)) := by
  have hn : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (sectionDiscountVar_gap hz hu hf hb hH)
    (tendsto_const_nhds.div_atTop hn)

theorem discountVariance_nonneg (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) :
    0 ≤ discountVariance π z H f :=
  intervalIntegral.integral_nonneg hH fun _ hs =>
    mul_nonneg (Real.exp_pos _).le (sectionVarAt_mem hz hu hf hb hs.1).1

end ParticleReview.Growing
