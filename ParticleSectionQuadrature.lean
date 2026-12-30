module

public import ParticleSectionCenter
import all ParticleSectionCenter

/-! # Quadrature for the deterministic conditional variance

The discrete moments use the geometric cut, hence the continuous means
at a slower clock. Both the first and the second moment are 2-Lipschitz
in this clock, giving an explicit error for the variance integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z f : X → ℝ} {H : ℝ}

def sectionVar (π : Measure X) (z : X → ℝ) (n j : ℕ) (f : X → ℝ) :=
  inflow π z n j (fun x => f x ^ 2) - (inflow π z n j f)^2

def sectionVarAt (π : Measure X) (z : X → ℝ) (f : X → ℝ) (s : ℝ) :=
  Real.exp s * (∫ x in {x | z x < Real.exp (-s)}, f x ^ 2 ∂π) -
    (Real.exp s * (∫ x in {x | z x < Real.exp (-s)}, f x ∂π)) ^ 2

def sectionVariance (π : Measure X) (z : X → ℝ) (H : ℝ) (f : X → ℝ) :=
  ∫ s in (0:ℝ)..H, sectionVarAt π z f s

omit [MeasurableSpace X] in
private theorem sq_unit (hb : ∀ x, |f x| ≤ 1) (x : X) : |f x ^ 2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hb x)

omit [IsProbabilityMeasure π] in
private theorem vol_cut (hz : Measurable z) (hu : π.map z = unitDraw) {s : ℝ} (hs : 0 ≤ s) :
    π.real {x | z x < Real.exp (-s)} = Real.exp (-s) := by
  change π.real (z ⁻¹' Iio (Real.exp (-s))) = _
  rw [measureReal_def, ← Measure.map_apply hz measurableSet_Iio, hu,
    Mix.coin_true ⟨_,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

private theorem avg_unit (hz : Measurable z) (hu : π.map z = unitDraw)
    (hb : ∀ x, |f x| ≤ 1) {s : ℝ} (hs : 0 ≤ s) : |avg π z f s| ≤ 1 := by
  rw [avg,abs_mul,abs_of_pos (Real.exp_pos _),← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x))
    (Real.exp_pos _).le).trans_eq ?_
  rw [vol_cut hz hu hs,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem sectionVarAt_mem (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    sectionVarAt π z f s ∈ Icc (0:ℝ) 1 := by
  let A := {x | z x < Real.exp (-s)}
  let m := avg π z f s
  change avg π z (fun x => f x ^ 2) s - m ^ 2 ∈ Icc (0:ℝ) 1
  refine ⟨?_, (sub_le_self _ (sq_nonneg _)).trans
    ((le_abs_self _).trans (avg_unit hz hu (sq_unit hb) hs))⟩
  have hi : Integrable f (π.restrict A) :=
    .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hj : Integrable (fun x => f x ^ 2) (π.restrict A) :=
    .of_bound (hf.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ (sq_unit hb))
  have he := integral_mono ((hi.const_mul (2*m)).sub (integrable_const (m^2))) hj
    (fun x => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f x - m)])
  simp only [Pi.sub_apply] at he
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const,smul_eq_mul,show π.real A = Real.exp (-s) from vol_cut hz hu hs] at he
  have hl := mul_le_mul_of_nonneg_left he (Real.exp_pos s).le
  have hm : Real.exp s * (∫ x in A, f x ∂π) = m := rfl
  rw [mul_sub,mul_left_comm _ (2*m),hm,← mul_assoc _ (Real.exp (-s)),
    ← Real.exp_add,add_neg_cancel,Real.exp_zero] at hl
  change 0 ≤ Real.exp s * (∫ x in A, f x ^ 2 ∂π) - m ^ 2
  linarith

private theorem sectionVar_slow (π : Measure X) (z f : X → ℝ) (n j : ℕ) :
    sectionVar π z n j f = sectionVarAt π z f (slow n j) := by
  rw [sectionVar,inflow_eq_avg,inflow_eq_avg]
  rfl

theorem sectionVar_mem (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n j : ℕ) :
    sectionVar π z n j f ∈ Icc (0:ℝ) 1 := by
  rw [sectionVar_slow]
  exact sectionVarAt_mem hz hu hf hb (slow_nonneg n j)

theorem sectionVarAt_continuous (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    ContinuousOn (sectionVarAt π z f) (Ici 0) :=
  (avg_continuous hz hu (hf.pow_const 2) (sq_unit hb)).sub
    ((avg_continuous hz hu hf hb).pow 2)

private theorem var_change (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |sectionVarAt π z f s - sectionVarAt π z f t| ≤ 6 * (t - s) := by
  let g (x) := f x ^ 2
  have he : |avg π z f s ^ 2 - avg π z f t ^ 2| ≤ 2 * (2 * (t - s)) := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add (avg_unit hz hu hb hs)
      (avg_unit hz hu hb (hs.trans hst))).trans_eq (by norm_num)))
        (avg_change hz hu hf hb hs hst) (abs_nonneg _) zero_le_two
  change |avg π z g s - avg π z f s ^ 2 - (avg π z g t - avg π z f t ^ 2)| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add
    (avg_change hz hu (hf.pow_const 2) (sq_unit hb) hs hst) he).trans_eq (by ring))

private theorem full_cells (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    {n j : ℕ} (hj : j ≤ NestedSampling.completed n H) :
    |(∑ i ∈ Finset.range j, sectionVar π z n i f) / population n -
      ∫ s in (0:ℝ)..(j / population n), sectionVarAt π z f s| ≤
        6 * (H+1) * H / population n := by
  let t (k : ℕ) := k / population n
  let η := 6 * (H+1) / population n
  have hn := pop_pos n
  have ht (k : ℕ) : 0 ≤ t k := div_nonneg (Nat.cast_nonneg _) hn.le
  have he (k : ℕ) : t (k+1) - t k = 1 / population n := by
    unfold t
    rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  have hm (k : ℕ) : t k ≤ t (k+1) := sub_nonneg.mp ((he k).symm ▸ (one_div_pos.mpr hn).le)
  have hi (k : ℕ) (_ : k < j) : IntervalIntegrable (sectionVarAt π z f) volume (t k) (t (k+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hm k)
      ((sectionVarAt_continuous hz hu hf hb).mono fun _ hx => (ht k).trans hx.1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show t 0 = 0 by simp [t]] at hsum
  rw [← hsum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range j, η * (1 / population n) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hslow := slow_gap hH (hk'.le.trans hj)
      have hc : sectionVar π z n k f / population n =
          ∫ _s in t k..t (k+1), sectionVar π z n k f := by
        rw [intervalIntegral.integral_const, smul_eq_mul, he]
        ring
      rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const (hi k hk'),
        ← Real.norm_eq_abs]
      apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) ?_).trans_eq
      · rw [he,abs_of_pos (one_div_pos.mpr hn)]
      intro s hs
      rw [uIoc_of_le (hm k)] at hs
      rw [Real.norm_eq_abs,sectionVar_slow]
      have hkt : slow n k ≤ t k := sub_nonneg.mp hslow.1
      refine (var_change hz hu hf hb (slow_nonneg n k) (hkt.trans hs.1.le)).trans ?_
      have hu' : t k - slow n k ≤ H / population n := hslow.2
      unfold η
      rw [mul_div_assoc, add_div]
      linarith [hs.2, he k]
    _ = η * t j := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold t; ring
    _ ≤ η * H := mul_le_mul_of_nonneg_left (mesh_le hH hj) (by unfold η; positivity)
    _ = _ := by unfold η; ring

theorem sectionVar_gap (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) (n : ℕ) :
    |(∑ i ∈ Finset.range (NestedSampling.completed n H), sectionVar π z n i f) / population n -
      sectionVariance π z H f| ≤ (6 * (H+1) * H + 1) / population n := by
  let k := NestedSampling.completed n H
  let t := k / population n
  have hn := pop_pos n
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn.le
  have htH : t ≤ H := mesh_le hH le_rfl
  have hgap : H - t ≤ 1 / population n := by
    rw [sub_le_iff_le_add, show t = _ from rfl, ← add_div, le_div_iff₀ hn, mul_comm H, add_comm]
    exact (Nat.lt_floor_add_one _).le
  have hc := sectionVarAt_continuous hz hu hf hb
  have h1 : IntervalIntegrable (sectionVarAt π z f) volume 0 t := ContinuousOn.intervalIntegrable_of_Icc ht (hc.mono fun _ hx => hx.1)
  have h2 : IntervalIntegrable (sectionVarAt π z f) volume t H := ContinuousOn.intervalIntegrable_of_Icc htH (hc.mono fun _ hx => ht.trans hx.1)
  rw [sectionVariance, add_div]
  refine (abs_sub_le _ (∫ s in (0:ℝ)..t, sectionVarAt π z f s) _).trans
    (add_le_add (full_cells hz hu hf hb hH le_rfl) ?_)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, sub_add_cancel_left,
    abs_neg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le htH] at hs
    obtain ⟨hl,hr⟩ := sectionVarAt_mem hz hu hf hb (ht.trans hs.1.le)
    rwa [Real.norm_eq_abs,abs_of_nonneg hl]
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr htH)]
  exact hgap

theorem sectionVar_sum (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j f) / population n) atTop (𝓝 (sectionVariance π z H f)) := by
  have hn : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (sectionVar_gap hz hu hf hb hH)
    (tendsto_const_nhds.div_atTop hn)

theorem sectionVariance_nonneg (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H) :
    0 ≤ sectionVariance π z H f :=
  intervalIntegral.integral_nonneg hH fun _ hs => (sectionVarAt_mem hz hu hf hb hs.1).1

end ParticleReview.Growing
