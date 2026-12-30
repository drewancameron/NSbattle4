module

public import ParticleSectionQuadrature
import all ParticleSectionQuadrature
import all ParticleSectionCenter

/-! # Conditional variance along a Lipschitz curve of marks

On every completed cell the mark is evaluated at the right endpoint
while the discrete section uses the pre-event radius. The conditional
variance pays separately for the change of mark and the change of cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z f u : X → ℝ} {H : ℝ}

def curveVariance (π : Measure X) (z : X → ℝ) (H : ℝ) (g : ℝ → X → ℝ) :=
  ∫ s in (0:ℝ)..H, sectionVarAt π z (g s) s

private theorem avg_diff_le (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hm : Measurable u) (hc : ∀ x, |u x| ≤ 1)
    {B : ℝ} (hd : ∀ x, |f x - u x| ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    |avg π z f s - avg π z u s| ≤ B := by
  let A := {x | z x < Real.exp (-s)}
  have hi : Integrable f (π.restrict A) :=
    .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hj : Integrable u (π.restrict A) :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ hc)
  unfold avg
  rw [← mul_sub,← integral_sub hi hj,abs_mul,abs_of_pos (Real.exp_pos _), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left
    (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hd x))
    (Real.exp_pos _).le).trans_eq ?_
  rw [show π.real A = Real.exp (-s) from vol_cut hz hu hs, mul_left_comm,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

private theorem sq_diff_le {x y B : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : |x - y| ≤ B) :
    |x^2 - y^2| ≤ 2 * B := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (by norm_num)))
    h (abs_nonneg _) zero_le_two

theorem sectionVarAt_mark_le (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hm : Measurable u) (hc : ∀ x, |u x| ≤ 1)
    {B : ℝ} (hd : ∀ x, |f x - u x| ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    |sectionVarAt π z f s - sectionVarAt π z u s| ≤ 4 * B := by
  have h1 := avg_diff_le hz hu hf hb hm hc hd hs
  have h2 := avg_diff_le hz hu (hf.pow_const 2) (sq_unit hb)
    (hm.pow_const 2) (sq_unit hc) (fun x => sq_diff_le (hb x) (hc x) (hd x)) hs
  rw [sectionVarAt,sectionVarAt,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h2
    (sq_diff_le (avg_unit hz hu hb hs) (avg_unit hz hu hc hs) h1)).trans_eq (by ring))

variable {g : ℝ → X → ℝ} {C : ℝ}

theorem curveVar_continuous (hz : Measurable z) (hu : π.map z = unitDraw)
    (hg : ∀ t, Measurable (g t)) (hb : ∀ t x, |g t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |g s x - g t x| ≤ C * |s-t|) :
    ContinuousOn (fun s => sectionVarAt π z (g s) s) (Ici 0) := by
  let K : NNReal := ⟨6 + 4 * C, by positivity⟩
  suffices LipschitzOnWith K (fun s => sectionVarAt π z (g s) s) (Ici 0) from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  have he : |sectionVarAt π z (g s) s - sectionVarAt π z (g s) t| ≤ 6 * |s-t| := by
    rcases le_total s t with h|h
    · rw [abs_sub_comm s,abs_of_nonneg (sub_nonneg.mpr h)]
      exact var_change hz hu (hg s) (hb s) hs h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact var_change hz hu (hg s) (hb s) ht h
  refine (abs_sub_le _ _ _).trans ((add_le_add he
    (sectionVarAt_mark_le hz hu (hg s) (hb s) (hg t) (hb t) (hg' s t) ht)).trans_eq ?_)
  change _ = (6 + 4 * C) * |s-t|
  ring

private theorem curve_cells (hz : Measurable z) (hu : π.map z = unitDraw)
    (hg : ∀ t, Measurable (g t)) (hb : ∀ t x, |g t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |g s x - g t x| ≤ C * |s-t|)
    (hH : 0 ≤ H)
    {n j : ℕ} (hj : j ≤ NestedSampling.completed n H) :
    |(∑ i ∈ Finset.range j, sectionVar π z n i (g ((i + 1 : ℝ) / population n))) / population n -
      ∫ s in (0:ℝ)..(j / population n), sectionVarAt π z (g s) s| ≤
        (6 * (H+1) + 4 * C) * H / population n := by
  let t (k : ℕ) := k / population n
  let η := (6 * (H+1) + 4 * C) / population n
  have hn := pop_pos n
  have ht (k : ℕ) : 0 ≤ t k := div_nonneg (Nat.cast_nonneg _) hn.le
  have he (k : ℕ) : t (k+1) - t k = 1 / population n := by
    unfold t
    rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]
  have hm (k : ℕ) : t k ≤ t (k+1) := sub_nonneg.mp ((he k).symm ▸ (one_div_pos.mpr hn).le)
  have hi (k : ℕ) (_ : k < j) : IntervalIntegrable (fun s => sectionVarAt π z (g s) s) volume (t k) (t (k+1)) :=
    ContinuousOn.intervalIntegrable_of_Icc (hm k)
      ((curveVar_continuous hz hu hg hb hC hg').mono fun _ hx => (ht k).trans hx.1)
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
      have hc : sectionVar π z n k (g ((k + 1 : ℝ) / population n)) / population n =
          ∫ _s in t k..t (k+1), sectionVar π z n k (g ((k + 1 : ℝ) / population n)) := by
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
      let u := ((k : ℝ) + 1) / population n
      have he' : u = t (k+1) := by simp [u,t]
      have ht' := (ht k).trans hs.1.le
      have hm' := sectionVarAt_mark_le hz hu (hg u) (hb u) (hg s) (hb s) (hg' u s) ht'
      have hd : |u-s| ≤ 1 / population n := by
        rw [he',abs_of_nonneg (sub_nonneg.mpr hs.2),← he k]
        exact sub_le_sub_left hs.1.le _
      refine (abs_sub_le _ _ _).trans ((add_le_add
        (var_change hz hu (hg u) (hb u) (slow_nonneg n k) (hkt.trans hs.1.le)) hm').trans ?_)
      have hu' : t k - slow n k ≤ H / population n := hslow.2
      unfold η
      rw [add_div,mul_div_assoc,add_div]
      refine add_le_add (mul_le_mul_of_nonneg_left (by linarith [hs.2, he k]) (by norm_num)) ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hC)
        (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
    _ = η * t j := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold t; ring
    _ ≤ η * H := mul_le_mul_of_nonneg_left (mesh_le hH hj) (by unfold η; positivity)
    _ = _ := by unfold η; ring

theorem curveVariance_gap (hz : Measurable z) (hu : π.map z = unitDraw)
    (hg : ∀ t, Measurable (g t)) (hb : ∀ t x, |g t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |g s x - g t x| ≤ C * |s-t|)
    (hH : 0 ≤ H) (n : ℕ) :
    |(∑ i ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n i (g ((i + 1 : ℝ) / population n))) / population n -
      curveVariance π z H g| ≤ ((6 * (H+1) + 4 * C) * H + 1) / population n := by
  let k := NestedSampling.completed n H
  let t := k / population n
  have hn := pop_pos n
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hn.le
  have htH : t ≤ H := mesh_le hH le_rfl
  have hgap : H - t ≤ 1 / population n := by
    rw [sub_le_iff_le_add, show t = _ from rfl, ← add_div, le_div_iff₀ hn, mul_comm H, add_comm]
    exact (Nat.lt_floor_add_one _).le
  have hc := curveVar_continuous hz hu hg hb hC hg'
  have h1 : IntervalIntegrable (fun s => sectionVarAt π z (g s) s) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht (hc.mono fun _ hx => hx.1)
  have h2 : IntervalIntegrable (fun s => sectionVarAt π z (g s) s) volume t H :=
    ContinuousOn.intervalIntegrable_of_Icc htH (hc.mono fun _ hx => ht.trans hx.1)
  rw [curveVariance, add_div]
  refine (abs_sub_le _ (∫ s in (0:ℝ)..t, sectionVarAt π z (g s) s) _).trans
    (add_le_add (curve_cells hz hu hg hb hC hg' hH le_rfl) ?_)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, sub_add_cancel_left,
    abs_neg, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · intro s hs
    rw [uIoc_of_le htH] at hs
    obtain ⟨hl,hr⟩ := sectionVarAt_mem hz hu (hg s) (hb s) (ht.trans hs.1.le)
    rwa [Real.norm_eq_abs,abs_of_nonneg hl]
  rw [one_mul,abs_of_nonneg (sub_nonneg.mpr htH)]
  exact hgap

theorem curveVariance_sum (hz : Measurable z) (hu : π.map z = unitDraw)
    (hg : ∀ t, Measurable (g t)) (hb : ∀ t x, |g t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |g s x - g t x| ≤ C * |s-t|)
    (hH : 0 ≤ H) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (g ((j + 1 : ℝ) / population n))) / population n)
      atTop (𝓝 (curveVariance π z H g)) := by
  have hn : Tendsto (fun n : ℕ => population n) atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (curveVariance_gap hz hu hg hb hC hg' hH)
    (tendsto_const_nhds.div_atTop hn)

theorem curveVariance_nonneg (hz : Measurable z) (hu : π.map z = unitDraw)
    (hg : ∀ t, Measurable (g t)) (hb : ∀ t x, |g t x| ≤ 1)
    (hH : 0 ≤ H) :
    0 ≤ curveVariance π z H g :=
  intervalIntegral.integral_nonneg hH fun s hs => (sectionVarAt_mem hz hu (hg s) (hb s) hs.1).1

end ParticleReview.Growing
