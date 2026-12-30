module

public import ParticlePoolExact
public import ParticleMixDraw
public import Challenge

/-! # Discrete fluid history for exact section moves

At event j the reference history has constant density N/r on strict
ranks below r = (N/(N+1))^j. Its density everywhere is at least N.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} {z f : X → ℝ} {a b : ℝ}

def radius (n j : ℕ) := (population n / (population n + 1)) ^ j

def inflow (π : Measure X) (z : X → ℝ) (n j : ℕ) (f : X → ℝ) :=
  (∫ x in {x | z x < radius n j}, f x ∂π) / radius n j

def fluid (π : Measure X) (z : X → ℝ) (n j : ℕ) (f : X → ℝ) :=
  population n * (∫ x, f x ∂π) + ∑ i ∈ Finset.range j, inflow π z n i f

theorem fluid_succ (π : Measure X) (z : X → ℝ) (n j : ℕ) (f : X → ℝ) :
    fluid π z n (j+1) f = fluid π z n j f + inflow π z n j f := by
  simp [fluid, Finset.sum_range_succ, add_assoc]

private theorem pop_pos (n : ℕ) : 0 < population n := by unfold population; positivity

theorem radius_pos (n j : ℕ) : 0 < radius n j := by
  have := pop_pos n
  unfold radius
  positivity

theorem radius_le_one (n j : ℕ) : radius n j ≤ 1 := by
  have := pop_pos n
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))

theorem radius_antitone (n : ℕ) : Antitone (radius n) := by
  have := pop_pos n
  exact pow_right_anti₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))

theorem inv_radius_le_exp (n j : ℕ) :
    (radius n j)⁻¹ ≤ Real.exp (j / population n) := by
  have hn := pop_pos n
  rw [radius, ← inv_pow, inv_div, add_div, div_self hn.ne', add_comm,
    show (j : ℝ) / population n = j * (1 / population n) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

private theorem cut_mass (hz : Measurable z) (hu : π.map z = unitDraw) (ha : a ∈ Icc (0:ℝ) 1) :
    π.real {x | z x < a} = a := by
  change π.real (z ⁻¹' Iio a) = _
  rw [measureReal_def, ← Measure.map_apply hz measurableSet_Iio, hu,
    Mix.coin_true ⟨a,ha⟩, ENNReal.toReal_ofReal ha.1]

variable [IsProbabilityMeasure π]

theorem abs_inflow_le (hz : Measurable z) (hu : π.map z = unitDraw)
    (hb : ∀ x, |f x| ≤ 1) (n j : ℕ) : |inflow π z n j f| ≤ 1 := by
  have hp := radius_pos n j
  rw [inflow, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hb x)).trans_eq ?_
  rw [cut_mass hz hu ⟨hp.le,radius_le_one n j⟩]

omit [IsProbabilityMeasure π] in
theorem fluid_below (hz : Measurable z) (n j : ℕ) (f : X → ℝ) (ha : a ≤ radius n j) :
    fluid π z n j (fun x => if z x < a then f x else 0) =
      population n / radius n j * ∫ x in {x | z x < a}, f x ∂π := by
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  change fluid π z n j ({x | z x < a}.indicator f) = _
  induction j with
  | zero => simp [fluid, radius, integral_indicator hs]
  | succ j ih =>
    have hl := ha.trans (radius_antitone n (Nat.le_succ j))
    have hs' : {x | z x < a} ⊆ {x | z x < radius n j} := fun _ h => lt_of_lt_of_le h hl
    rw [fluid_succ, ih hl, inflow, integral_indicator hs, Measure.restrict_restrict hs,
      inter_eq_self_of_subset_left hs']
    have hn := pop_pos n
    have hr := radius_pos n j
    rw [show radius n (j+1) = radius n j * (population n / (population n + 1)) from pow_succ _ _]
    field_simp

omit [IsProbabilityMeasure π] in
private theorem fluid_at_radius (hz : Measurable z) (hu : π.map z = unitDraw) (n j : ℕ) :
    fluid π z n j (fun x => if z x < radius n j then 1 else 0) = population n := by
  rw [fluid_below hz n j (fun _ => 1) le_rfl, setIntegral_const, smul_eq_mul, mul_one,
    cut_mass hz hu ⟨(radius_pos n j).le,radius_le_one n j⟩, div_mul_cancel₀ _ (radius_pos n j).ne']

private theorem cut_change (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ 1) :
    |(∫ x in {x | z x < b}, f x ∂π) - ∫ x in {x | z x < a}, f x ∂π| ≤ b - a := by
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  have hi : Integrable f π := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hc)
  have ht : {x | z x < a} ⊆ {x | z x < b} := fun _ h => lt_of_lt_of_le h hab
  rw [← setIntegral_sdiff hs hi.integrableOn ht, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) (fun x _ => hc x)).trans_eq ?_
  rw [measureReal_sdiff ht hs, cut_mass hz hu ha, cut_mass hz hu hb, one_mul]

omit [IsProbabilityMeasure π] in
private theorem inflow_cut (hz : Measurable z) (n j : ℕ) (f : X → ℝ) (a : ℝ) :
    inflow π z n j (fun x => if z x < a then f x else 0) =
      (∫ x in {x | z x < min a (radius n j)}, f x ∂π) / radius n j := by
  have hs : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  change inflow π z n j ({x | z x < a}.indicator f) = _
  rw [inflow, integral_indicator hs, Measure.restrict_restrict hs]
  simp only [lt_min_iff, ofPred_and]

private theorem fluid_change (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b)
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ 1) (n j : ℕ) :
    max ((b-a) * population n)
      |fluid π z n j (fun x => if z x < b then f x else 0) -
        fluid π z n j (fun x => if z x < a then f x else 0)| ≤
      fluid π z n j (fun x => if z x < b then 1 else 0) -
        fluid π z n j (fun x => if z x < a then 1 else 0) := by
  induction j with
  | zero =>
    have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (g : X → ℝ) :
        fluid π z n 0 (fun x => if z x < t then g x else 0) =
          population n * ∫ x in {x | z x < t}, g x ∂π := by
      rw [fluid_below hz n 0 g (by simpa [radius] using ht.2)]
      simp [radius]
    rw [he b hb, he a ha, he b hb, he a ha, setIntegral_const, setIntegral_const,
      cut_mass hz hu ha, cut_mass hz hu hb, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← mul_sub, ← mul_sub, abs_mul, abs_of_pos (pop_pos n)]
    exact max_le (mul_comm _ _).le
      (mul_le_mul_of_nonneg_left (cut_change hz hu ha hb hab hf hc) (pop_pos n).le)
  | succ j ih =>
    have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : min t (radius n j) ∈ Icc (0:ℝ) 1 :=
      ⟨le_min ht.1 (radius_pos n j).le,(min_le_left _ _).trans ht.2⟩
    have he := cut_change hz hu (hm a ha) (hm b hb) (min_le_min_right _ hab) hf hc
    simp only [fluid_succ, inflow_cut hz, setIntegral_const, smul_eq_mul, mul_one,
      cut_mass hz hu (hm a ha), cut_mass hz hu (hm b hb)]
    rw [add_sub_add_comm, add_sub_add_comm, ← sub_div, ← sub_div]
    obtain ⟨hl,hr⟩ := max_le_iff.mp ih
    have hp := radius_pos n j
    refine max_le (hl.trans (le_add_of_nonneg_right
      (div_nonneg ((abs_nonneg _).trans he) hp.le))) ((abs_add_le _ _).trans (add_le_add hr ?_))
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right he hp.le

private theorem radius_change (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : a ∈ Icc (0:ℝ) 1) (hf : Measurable f) (hc : ∀ x, |f x| ≤ 1) (n j : ℕ) :
    max (|a - radius n j| * population n)
      |fluid π z n j (fun x => if z x < a then f x else 0) -
        fluid π z n j (fun x => if z x < radius n j then f x else 0)| ≤
      |fluid π z n j (fun x => if z x < a then 1 else 0) - population n| := by
  have hr : radius n j ∈ Icc (0:ℝ) 1 := ⟨(radius_pos n j).le,radius_le_one n j⟩
  rcases le_total (radius n j) a with h|h
  · have he := fluid_change hz hu hr ha h hf hc n j
    rw [fluid_at_radius hz hu] at he
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact he.trans (le_abs_self _)
  · have he := fluid_change hz hu ha hr h hf hc n j
    rw [fluid_at_radius hz hu] at he
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm,abs_sub_comm
      (fluid π z n j (fun x => if z x < a then 1 else 0))]
    exact he.trans (le_abs_self _)

/-- The discrepancy of the strict count locates the cut. -/
theorem fluid_radius_le (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : a ∈ Icc (0:ℝ) 1) (n j : ℕ) :
    |a - radius n j| * population n ≤
      |fluid π z n j (fun x => if z x < a then 1 else 0) - population n| :=
  (max_le_iff.mp (radius_change hz hu ha (f := fun _ => 1) measurable_const
    (fun _ => by simp) n j)).1

private theorem cut_gap (hz : Measurable z) (hu : π.map z = unitDraw)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hf : Measurable f) (hc : ∀ x, |f x| ≤ 1) :
    |(∫ x in {x | z x < b}, f x ∂π) - ∫ x in {x | z x < a}, f x ∂π| ≤ |a - b| := by
  rcases le_total a b with h|h
  · rw [abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr h)]
    exact cut_change hz hu ha hb h hf hc
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  exact cut_change hz hu hb ha h hf hc

variable {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

/-- Invariance at the actual cut and the reference density below the
radius control the birth drift entirely by the strict-count discrepancy. -/
theorem fluid_sectionStep_le (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z) (hu : π.map z = unitDraw) (ha : a ∈ Icc (0:ℝ) 1)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n j : ℕ) :
    |fluid π z n j (fun x => if z x < a then Pool.sectionStep D Q z a f x else 0) -
      population n * inflow π z n j f| ≤
      (2 * Real.exp (j / population n) + 1) *
        |fluid π z n j (fun x => if z x < a then 1 else 0) - population n| := by
  let g := Pool.sectionStep D Q z a f
  have hg : Measurable g := Pool.measurable_sectionStep D Q hz hf a
  have hc (x) : |g x| ≤ 1 :=
    Pool.abs_expect_le (D x) fun w => Pool.abs_sectionMean_le (Q w) hz hb a x
  have hr : radius n j ∈ Icc (0:ℝ) 1 := ⟨(radius_pos n j).le,radius_le_one n j⟩
  have hi : |(∫ x in {x | z x < radius n j}, g x ∂π) -
      ∫ x in {x | z x < radius n j}, f x ∂π| ≤ 2 * |a - radius n j| := by
    have he := cut_gap hz hu ha hr hg hc
    rw [show (∫ x in {x | z x < a}, g x ∂π) = ∫ x in {x | z x < a}, f x ∂π from
      Pool.sectionStep_invariant h hz hf hb a] at he
    rw [two_mul]
    refine (abs_sub_le _ (∫ x in {x | z x < a}, f x ∂π) _).trans (add_le_add he ?_)
    rw [abs_sub_comm]
    exact cut_gap hz hu ha hr hf hb
  obtain ⟨hd,he⟩ := max_le_iff.mp (radius_change hz hu ha hg hc n j)
  rw [add_mul,one_mul,add_comm (_ * Real.exp _ * _)]
  refine (abs_sub_le _ (fluid π z n j (fun x => if z x < radius n j then g x else 0)) _).trans
    (add_le_add he ?_)
  rw [fluid_below hz n j g le_rfl, inflow, ← mul_div_assoc, mul_comm (population n)
      (∫ x in {x | z x < radius n j}, f x ∂π), mul_div_assoc, mul_comm _ (population n / _),
      ← mul_sub,abs_mul,abs_of_pos (div_pos (pop_pos n) (radius_pos n j))]
  calc
    _ ≤ population n / radius n j * (2 * |a - radius n j|) :=
      mul_le_mul_of_nonneg_left hi (div_nonneg (pop_pos n).le hr.1)
    _ = 2 * (radius n j)⁻¹ * (|a - radius n j| * population n) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (inv_radius_le_exp n j) (by norm_num))
      hd (mul_nonneg (abs_nonneg _) (pop_pos n).le) (by positivity)

end ParticleReview.Growing
