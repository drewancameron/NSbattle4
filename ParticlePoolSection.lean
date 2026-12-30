module

public import ParticlePoolScalar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.LinearCombination

/-! # Exact conditional sections on product coordinates

The prior is `ν.prod μ` on `W × X`. The first coordinate is retained and the
second is redrawn from `μ` conditioned on the strict cut `{z < a}` of the
section through `w`. When that section has zero mass the seed is held.
These proofs for the constrained Gibbs step are independent of the
finite-pool approximation in `ParticlePoolLimit`.

* `sec μ z a f` is the conditional expectation operator with the fallback.
* `sec_balance` is detailed balance on the strict cut for bounded tests.
* `abs_sec_sub_le` bounds the change between two cuts by the conditional
  mass ratio `gap`, and `sec_ind_sub` shows the ratio is attained.
* `secMass_mul_gap_le` is the strip estimate on one section.
* `integral_secMass_mul_gap_le` and `sec_variation` are the averaged bounds.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace ParticleReview.Pool

variable {W X : Type}

/-- Indicator of the strict cut `{z < a}`. -/
def ind (z : W × X → ℝ) (a : ℝ) (p : W × X) : ℝ := if z p < a then 1 else 0

theorem ind_nonneg (z : W × X → ℝ) (a : ℝ) (p : W × X) : 0 ≤ ind z a p := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (z : W × X → ℝ) (a : ℝ) (p : W × X) : ind z a p ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mono (z : W × X → ℝ) {a b : ℝ} (hab : a ≤ b) (p : W × X) :
    ind z a p ≤ ind z b p := by
  unfold ind
  by_cases h : z p < a
  · rw [ite_eq_left h, ite_eq_left (h.trans_le hab)]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

theorem ind_mul_ind (z : W × X → ℝ) {a b : ℝ} (hab : a ≤ b) (p : W × X) :
    ind z b p * ind z a p = ind z a p := by
  unfold ind
  by_cases h : z p < a
  · rw [ite_eq_left h, ite_eq_left (h.trans_le hab), mul_one]
  · rw [ite_eq_right h, mul_zero]

theorem abs_ind_mul_le (z : W × X → ℝ) (a : ℝ) (p : W × X) (u : ℝ) :
    |ind z a p * u| ≤ |u| := by
  unfold ind; split_ifs <;> simp

/-- The difference of two cut indicators is the indicator of the strip. -/
theorem ind_sub_ind (z : W × X → ℝ) {a b : ℝ} (hab : a ≤ b) (p : W × X) :
    ind z b p - ind z a p = if a ≤ z p ∧ z p < b then 1 else 0 := by
  unfold ind
  by_cases h : z p < a
  · rw [ite_eq_left h, ite_eq_left (h.trans_le hab), ite_eq_right (fun hc => not_le.mpr h hc.1), sub_self]
  · by_cases h' : z p < b
    · rw [ite_eq_right h, ite_eq_left h', ite_eq_left ⟨not_lt.mp h, h'⟩, sub_zero]
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right (fun hc => h' hc.2), sub_zero]

/-! ### Scalar estimates -/

private theorem scalar_strip {p q : ℝ} (hpq : p ≤ q) (hq : 0 < q) :
    p * (1 - p / q) ≤ q - p := by
  have h1 : p / q ≤ 1 := (div_le_one hq).mpr hpq
  have c2 : p / q * q = p := div_mul_cancel₀ p hq.ne'
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hpq), c2]

private theorem scalar_tv {A A' p q B : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hA : |A| ≤ B * p) (hS : |A' - A| ≤ B * (q - p)) :
    |A' / q - A / p| ≤ 2 * B * (1 - p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have c1 : A / p * (p / q) = A / q := by
    rw [div_mul_div_comm, mul_comm A p, mul_div_mul_left _ _ hp.ne']
  have c2 : p / q * q = p := div_mul_cancel₀ p hq.ne'
  have e : A' / q - A / p = (A' - A) / q - A / p * (1 - p / q) := by
    linear_combination (-1 : ℝ) * c1
  have h3 : 0 ≤ 1 - p / q := sub_nonneg.mpr ((div_le_one hq).mpr hpq)
  have h1 : |(A' - A) / q| ≤ B * (1 - p / q) := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have e' : B * (1 - p / q) * q = B * (q - p) := by linear_combination (-B) * c2
    rw [e']; exact hS
  have h2 : |A / p| ≤ B := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; exact hA
  obtain ⟨l1, u1⟩ := abs_le.mp h1
  obtain ⟨l2, u2⟩ := abs_le.mp h2
  have m1 := mul_le_mul_of_nonneg_right l2 h3
  have m2 := mul_le_mul_of_nonneg_right u2 h3
  rw [e, abs_le]
  constructor <;> linarith

private theorem scalar_tv_center {A A' p q B c : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hA : |A - c * p| ≤ B * p) (hS : |A' - A - c * (q - p)| ≤ B * (q - p)) :
    |A' / q - A / p| ≤ 2 * B * (1 - p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have e : A' / q - A / p = (A' - c * q) / q - (A - c * p) / p := by
    rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc, div_self hq.ne', div_self hp.ne']
    ring
  have hS' : |(A' - c * q) - (A - c * p)| ≤ B * (q - p) := by
    have e' : (A' - c * q) - (A - c * p) = A' - A - c * (q - p) := by ring
    rw [e']; exact hS
  rw [e]
  exact scalar_tv hp hpq hA hS'

variable [MeasurableSpace W] [MeasurableSpace X]
variable {z f g : W × X → ℝ} {a b c B C : ℝ}

/-! ### Definitions -/

/-- Unnormalised integral of `f` over the strict cut of the section through `w`. -/
def part (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (f : W × X → ℝ) (w : W) : ℝ :=
  ∫ y, ind z a (w, y) * f (w, y) ∂μ

/-- Mass of the strict cut of the section through `w`. -/
def secMass (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (w : W) : ℝ :=
  mass μ (fun y => z (w, y)) a

/-- Exact conditional redraw of the second coordinate on the strict cut.
A section of zero mass holds the seed. -/
def sec (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (f : W × X → ℝ) (p : W × X) : ℝ :=
  if secMass μ z a p.1 = 0 then f p else part μ z a f p.1 / secMass μ z a p.1

/-- Upper bound on total variation at cuts `a ≤ b`. The smaller cut
attains the bound when it has positive conditional mass. -/
def gap (μ : Measure X) (z : W × X → ℝ) (a b : ℝ) (w : W) : ℝ :=
  if secMass μ z b w = 0 then 0 else 1 - secMass μ z a w / secMass μ z b w

omit [MeasurableSpace W] in
theorem secMass_eq (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (w : W) :
    secMass μ z a w = ∫ y, ind z a (w, y) ∂μ := rfl

omit [MeasurableSpace W] in
theorem secMass_nonneg (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (w : W) :
    0 ≤ secMass μ z a w := by
  rw [secMass_eq]; exact integral_nonneg fun y => ind_nonneg z a (w, y)

/-! ### Measurability and integrability -/

theorem measurable_ind (hz : Measurable z) (a : ℝ) : Measurable (ind z a) := by
  show Measurable fun p => if z p < a then (1:ℝ) else 0
  exact Measurable.ite (measurableSet_lt hz measurable_const) measurable_const measurable_const

private theorem integrable_of_abs_le {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsFiniteMeasure ρ] {F : Ω → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ ω, |F ω| ≤ K) :
    Integrable F ρ :=
  Integrable.of_bound hF.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hK ω))

omit [MeasurableSpace W] [MeasurableSpace X] in
private theorem abs_le_of_center (bg : ∀ p, |g p - c| ≤ B) (p : W × X) : |g p| ≤ |c| + B := by
  have h := abs_sub_abs_le_abs_sub (g p) c
  linarith [bg p]

theorem integrable_ind (ρ : Measure (W × X)) [IsFiniteMeasure ρ] (hz : Measurable z) (a : ℝ) :
    Integrable (ind z a) ρ :=
  integrable_of_abs_le (measurable_ind hz a) (K := 1) fun p => by
    rw [abs_of_nonneg (ind_nonneg z a p)]; exact ind_le_one z a p

theorem integrable_ind_section (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ)
    (w : W) : Integrable (fun y => ind z a (w, y)) μ :=
  integrable_of_abs_le ((measurable_ind hz a).comp (measurable_const.prodMk measurable_id))
    (K := 1) fun y => by
      rw [abs_of_nonneg (ind_nonneg z a (w, y))]; exact ind_le_one z a (w, y)

theorem integrable_ind_mul_section (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z)
    (a : ℝ) (hf : Measurable f) (bf : ∀ p, |f p| ≤ B) (w : W) :
    Integrable (fun y => ind z a (w, y) * f (w, y)) μ :=
  integrable_of_abs_le
    (((measurable_ind hz a).mul hf).comp (measurable_const.prodMk measurable_id))
    (K := B) fun y => (abs_ind_mul_le z a (w, y) _).trans (bf (w, y))

theorem measurable_part (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) : Measurable (part μ z a f) := by
  have h : StronglyMeasurable fun p : W × X => ind z a p * f p :=
    ((measurable_ind hz a).mul hf).stronglyMeasurable
  exact (h.integral_prod_right' (ν := μ)).measurable

theorem measurable_secMass (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ) :
    Measurable (secMass μ z a) := by
  have h : StronglyMeasurable (ind z a) := (measurable_ind hz a).stronglyMeasurable
  exact (h.integral_prod_right' (ν := μ)).measurable

theorem measurable_sec (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) : Measurable (sec μ z a f) := by
  have hq : Measurable fun p : W × X => secMass μ z a p.1 :=
    (measurable_secMass μ hz a).comp measurable_fst
  have hp : Measurable fun p : W × X => part μ z a f p.1 :=
    (measurable_part μ hz a hf).comp measurable_fst
  show Measurable fun p : W × X =>
    if secMass μ z a p.1 = 0 then f p else part μ z a f p.1 / secMass μ z a p.1
  exact Measurable.ite (measurableSet_eq_fun hq measurable_const) hf (hp.div hq)

theorem measurable_gap (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a b : ℝ) :
    Measurable (gap μ z a b) := by
  have ha := measurable_secMass μ hz a
  have hb := measurable_secMass μ hz b
  show Measurable fun w =>
    if secMass μ z b w = 0 then (0:ℝ) else 1 - secMass μ z a w / secMass μ z b w
  exact Measurable.ite (measurableSet_eq_fun hb measurable_const) measurable_const
    (measurable_const.sub (ha.div hb))

/-! ### Section masses -/

theorem secMass_mono (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (w : W) : secMass μ z a w ≤ secMass μ z b w := by
  rw [secMass_eq, secMass_eq]
  exact integral_mono (integrable_ind_section μ hz a w) (integrable_ind_section μ hz b w)
    fun y => ind_mono z hab (w, y)

theorem mass_prod (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hz : Measurable z) (a : ℝ) : mass (ν.prod μ) z a = ∫ w, secMass μ z a w ∂ν :=
  integral_prod (ind z a) (integrable_ind (ν.prod μ) hz a)

theorem integrable_secMass (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ) : Integrable (secMass μ z a) ν :=
  (integrable_ind (ν.prod μ) hz a).integral_prod_left

/-- The mass between two cuts is the mass of the strip. -/
theorem mass_sub_mass (ρ : Measure (W × X)) [IsFiniteMeasure ρ] (hz : Measurable z)
    (hab : a ≤ b) :
    mass ρ z b - mass ρ z a = ∫ p, (if a ≤ z p ∧ z p < b then (1:ℝ) else 0) ∂ρ := by
  have h : mass ρ z b - mass ρ z a = ∫ p, (ind z b p - ind z a p) ∂ρ :=
    (integral_sub (integrable_ind ρ hz b) (integrable_ind ρ hz a)).symm
  rw [h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => ind_sub_ind z hab p)

/-! ### Bounds on one section -/

private theorem weighted_center {μ : Measure X} {h u : X → ℝ} {c B : ℝ}
    (hh : Integrable h μ) (hhu : Integrable (fun y => h y * u y) μ) (h0 : ∀ y, 0 ≤ h y)
    (bu : ∀ y, |u y - c| ≤ B) :
    |(∫ y, h y * u y ∂μ) - c * ∫ y, h y ∂μ| ≤ B * ∫ y, h y ∂μ := by
  have e1 : (∫ y, (h y * u y - h y * c) ∂μ) = (∫ y, h y * u y ∂μ) - c * ∫ y, h y ∂μ := by
    rw [integral_sub hhu (hh.mul_const c), integral_mul_const, mul_comm c]
  have k := norm_integral_le_of_norm_le (μ := μ) (f := fun y => h y * u y - h y * c)
    (hh.mul_const B) (Filter.Eventually.of_forall fun y => by
      show ‖h y * u y - h y * c‖ ≤ h y * B
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 y)]
      exact mul_le_mul_of_nonneg_left (bu y) (h0 y))
  rw [e1, integral_mul_const, Real.norm_eq_abs] at k
  rw [mul_comm B]; exact k

/-- Centred bound for the unnormalised section integral. -/
theorem abs_part_center_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ)
    (hg : Measurable g) (bg : ∀ p, |g p - c| ≤ B) (w : W) :
    |part μ z a g w - c * secMass μ z a w| ≤ B * secMass μ z a w :=
  weighted_center (h := fun y => ind z a (w, y)) (u := fun y => g (w, y))
    (integrable_ind_section μ hz a w)
    (integrable_ind_mul_section μ hz a hg (abs_le_of_center bg) w)
    (fun y => ind_nonneg z a (w, y)) (fun y => bg (w, y))

/-- Centred bound for the contribution of the strip between two cuts. -/
theorem abs_part_strip_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z)
    (hab : a ≤ b) (hg : Measurable g) (bg : ∀ p, |g p - c| ≤ B) (w : W) :
    |part μ z b g w - part μ z a g w - c * (secMass μ z b w - secMass μ z a w)| ≤
      B * (secMass μ z b w - secMass μ z a w) := by
  have ia := integrable_ind_mul_section μ hz a hg (abs_le_of_center bg) w
  have ib := integrable_ind_mul_section μ hz b hg (abs_le_of_center bg) w
  have ja := integrable_ind_section μ hz a w
  have jb := integrable_ind_section μ hz b w
  have e1 : (∫ y, (ind z b (w, y) - ind z a (w, y)) * g (w, y) ∂μ) =
      part μ z b g w - part μ z a g w := by
    simp only [sub_mul]
    exact integral_sub ib ia
  have e2 : (∫ y, (ind z b (w, y) - ind z a (w, y)) ∂μ) =
      secMass μ z b w - secMass μ z a w := integral_sub jb ja
  have k : |(∫ y, (ind z b (w, y) - ind z a (w, y)) * g (w, y) ∂μ) -
      c * ∫ y, (ind z b (w, y) - ind z a (w, y)) ∂μ| ≤
      B * ∫ y, (ind z b (w, y) - ind z a (w, y)) ∂μ :=
    weighted_center (h := fun y => ind z b (w, y) - ind z a (w, y)) (u := fun y => g (w, y))
      (jb.sub ja)
      ((ib.sub ia).congr (Filter.Eventually.of_forall fun y => (sub_mul _ _ _).symm))
      (fun y => sub_nonneg.mpr (ind_mono z hab (w, y))) (fun y => bg (w, y))
  rw [e1, e2] at k
  exact k

omit [MeasurableSpace W] in
theorem part_const (μ : Measure X) (z : W × X → ℝ) (a c : ℝ) (w : W) :
    part μ z a (fun _ => c) w = secMass μ z a w * c := by
  show (∫ y, ind z a (w, y) * c ∂μ) = _
  rw [integral_mul_const, secMass_eq]

/-! ### The conditional operator -/

omit [MeasurableSpace W] in
@[simp] theorem sec_const (μ : Measure X) (z : W × X → ℝ) (a c : ℝ) (p : W × X) :
    sec μ z a (fun _ => c) p = c := by
  unfold sec
  split_ifs with h
  · rfl
  · rw [part_const, mul_div_cancel_left₀ _ h]

/-- The redraw keeps values within `B` of `c` whenever the test does. -/
theorem abs_sec_center_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ)
    (hg : Measurable g) (bg : ∀ p, |g p - c| ≤ B) (p : W × X) :
    |sec μ z a g p - c| ≤ B := by
  unfold sec
  split_ifs with h
  · exact bg p
  · have hq : 0 < secMass μ z a p.1 := lt_of_le_of_ne (secMass_nonneg μ z a p.1) (Ne.symm h)
    have e : part μ z a g p.1 / secMass μ z a p.1 - c =
        (part μ z a g p.1 - c * secMass μ z a p.1) / secMass μ z a p.1 := by
      rw [sub_div, mul_div_assoc, div_self h, mul_one]
    rw [e, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    exact abs_part_center_le μ hz a hg bg p.1

theorem abs_sec_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ)
    (hf : Measurable f) (bf : ∀ p, |f p| ≤ B) (p : W × X) : |sec μ z a f p| ≤ B := by
  have h := abs_sec_center_le μ hz a hf (c := 0) (B := B) (fun q => by rw [sub_zero]; exact bf q) p
  rwa [sub_zero] at h

/-! ### Detailed balance on the strict cut -/

omit [MeasurableSpace W] in
/-- On one section the pairing of a restricted test with the redraw is symmetric.
On a null section the redraw is the identity. -/
theorem section_pair (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (f g : W × X → ℝ) (w : W) :
    ∫ x, ind z a (w, x) * f (w, x) * sec μ z a g (w, x) ∂μ =
      if secMass μ z a w = 0 then ∫ x, ind z a (w, x) * f (w, x) * g (w, x) ∂μ
      else part μ z a f w * part μ z a g w / secMass μ z a w := by
  by_cases h : secMass μ z a w = 0
  · simp only [sec, h, ite_true]
  · simp only [sec, h, ite_false]
    rw [integral_mul_const]
    exact (mul_div_assoc (part μ z a f w) (part μ z a g w) (secMass μ z a w)).symm

theorem integrable_pair (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hz : Measurable z) (a : ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ p, |f p| ≤ B) (bg : ∀ p, |g p| ≤ C) :
    Integrable (fun p => ind z a p * f p * sec μ z a g p) (ν.prod μ) :=
  integrable_of_abs_le (((measurable_ind hz a).mul hf).mul (measurable_sec μ hz a hg))
    (K := B * C) fun p => by
      rw [mul_assoc]
      refine (abs_ind_mul_le z a p _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (bf p) (abs_sec_le μ hz a hg bg p) (abs_nonneg _)
        ((abs_nonneg _).trans (bf p))

/-- **Detailed balance on the strict cut**, including sections of zero mass. -/
theorem sec_balance (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hz : Measurable z) (a : ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ p, |f p| ≤ B) (bg : ∀ p, |g p| ≤ C) :
    ∫ p, ind z a p * f p * sec μ z a g p ∂ν.prod μ =
      ∫ p, ind z a p * g p * sec μ z a f p ∂ν.prod μ := by
  rw [integral_prod _ (integrable_pair ν μ hz a hf hg bf bg),
    integral_prod _ (integrable_pair ν μ hz a hg hf bg bf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show (∫ x, ind z a (w, x) * f (w, x) * sec μ z a g (w, x) ∂μ) =
    ∫ x, ind z a (w, x) * g (w, x) * sec μ z a f (w, x) ∂μ
  rw [section_pair, section_pair]
  split_ifs with h
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_right_comm _ _ _)
  · rw [mul_comm (part μ z a f w)]

/-- The restricted prior is invariant. -/
theorem sec_invariant (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hz : Measurable z) (a : ℝ) (hg : Measurable g) (bg : ∀ p, |g p| ≤ C) :
    ∫ p, ind z a p * sec μ z a g p ∂ν.prod μ = ∫ p, ind z a p * g p ∂ν.prod μ := by
  have h := sec_balance ν μ hz a (f := fun _ => (1:ℝ)) (g := g) (B := 1) (C := C)
    measurable_const hg (fun _ => by simp) bg
  simpa only [mul_one, sec_const] using h

/-! ### Two cuts on one section -/

theorem gap_nonneg (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (w : W) : 0 ≤ gap μ z a b w := by
  unfold gap
  split_ifs with h
  · exact le_rfl
  · have hq : 0 < secMass μ z b w := lt_of_le_of_ne (secMass_nonneg μ z b w) (Ne.symm h)
    rw [sub_nonneg, div_le_one hq]
    exact secMass_mono μ hz hab w

omit [MeasurableSpace W] in
theorem gap_le_one (μ : Measure X) (z : W × X → ℝ) (a b : ℝ) (w : W) : gap μ z a b w ≤ 1 := by
  unfold gap
  split_ifs with h
  · exact zero_le_one
  · exact sub_le_self _ (div_nonneg (secMass_nonneg μ z a w) (secMass_nonneg μ z b w))

/-- **Conditional variation.** A test within `B` of `c` changes by at most
`2 * B * gap` between the two redraws, at every seed. -/
theorem abs_sec_sub_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (hg : Measurable g) (bg : ∀ p, |g p - c| ≤ B) (p : W × X) :
    |sec μ z b g p - sec μ z a g p| ≤ 2 * B * gap μ z a b p.1 := by
  have h0 := secMass_nonneg μ z a p.1
  have hm := secMass_mono μ hz hab p.1
  have sa := abs_le.mp (abs_sec_center_le μ hz a hg bg p)
  have sb := abs_le.mp (abs_sec_center_le μ hz b hg bg p)
  by_cases hb0 : secMass μ z b p.1 = 0
  · have ha0 : secMass μ z a p.1 = 0 := le_antisymm (hm.trans_eq hb0) h0
    simp [sec, gap, ha0, hb0]
  · by_cases ha0 : secMass μ z a p.1 = 0
    · have hgap : gap μ z a b p.1 = 1 := by simp [gap, hb0, ha0]
      rw [hgap, mul_one, abs_le]
      constructor <;> linarith [sa.1, sa.2, sb.1, sb.2]
    · have hapos : 0 < secMass μ z a p.1 := lt_of_le_of_ne h0 (Ne.symm ha0)
      have k := scalar_tv_center hapos hm (abs_part_center_le μ hz a hg bg p.1)
        (abs_part_strip_le μ hz hab hg bg p.1)
      simp only [sec, gap, ite_eq_right ha0, ite_eq_right hb0]
      exact k

omit [MeasurableSpace W] in
theorem sec_ind (μ : Measure X) (z : W × X → ℝ) (hab : a ≤ b) (p : W × X)
    (hb : secMass μ z b p.1 ≠ 0) :
    sec μ z b (ind z a) p = secMass μ z a p.1 / secMass μ z b p.1 := by
  have e : part μ z b (ind z a) p.1 = secMass μ z a p.1 := by
    rw [secMass_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => ind_mul_ind z hab (p.1, y))
  simp only [sec, ite_eq_right hb, e]

/-- The smaller cut itself attains the conditional mass ratio. With the centre
`1/2` and radius `1/2` in `abs_sec_sub_le`, this identifies `gap` as the total
variation on sections where the smaller cut has positive mass. -/
theorem sec_ind_sub (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (p : W × X) (ha : secMass μ z a p.1 ≠ 0) :
    sec μ z a (ind z a) p - sec μ z b (ind z a) p = gap μ z a b p.1 := by
  have h0 := secMass_nonneg μ z a p.1
  have hm := secMass_mono μ hz hab p.1
  have hb : secMass μ z b p.1 ≠ 0 := ((lt_of_le_of_ne h0 (Ne.symm ha)).trans_le hm).ne'
  rw [sec_ind μ z le_rfl p ha, sec_ind μ z hab p hb, div_self ha]
  simp only [gap, ite_eq_right hb]

/-- **Strip estimate on one section.** -/
theorem secMass_mul_gap_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z)
    (hab : a ≤ b) (w : W) :
    secMass μ z a w * gap μ z a b w ≤ secMass μ z b w - secMass μ z a w := by
  have hm := secMass_mono μ hz hab w
  unfold gap
  split_ifs with h
  · rw [mul_zero]; exact sub_nonneg.mpr hm
  · exact scalar_strip hm (lt_of_le_of_ne (secMass_nonneg μ z b w) (Ne.symm h))

/-! ### Averaged bounds -/

theorem integrable_secMass_mul_gap (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b) :
    Integrable (fun w => secMass μ z a w * gap μ z a b w) ν :=
  ((integrable_secMass ν μ hz b).sub (integrable_secMass ν μ hz a)).mono'
    ((measurable_secMass μ hz a).mul (measurable_gap μ hz a b)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      show ‖secMass μ z a w * gap μ z a b w‖ ≤ secMass μ z b w - secMass μ z a w
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (secMass_nonneg μ z a w) (gap_nonneg μ hz hab w))]
      exact secMass_mul_gap_le μ hz hab w)

/-- **Averaged total variation.** The section mass times the conditional
variation integrates to at most the prior mass of the strip. -/
theorem integral_secMass_mul_gap_le (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b) :
    ∫ w, secMass μ z a w * gap μ z a b w ∂ν ≤
      mass (ν.prod μ) z b - mass (ν.prod μ) z a := by
  have ia := integrable_secMass ν μ hz a
  have ib := integrable_secMass ν μ hz b
  rw [mass_prod ν μ hz b, mass_prod ν μ hz a, ← integral_sub ib ia]
  exact integral_mono (integrable_secMass_mul_gap ν μ hz hab) (ib.sub ia)
    fun w => secMass_mul_gap_le μ hz hab w

/-- **Integrated variation on the smaller cut.** -/
theorem sec_variation (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hz : Measurable z) (hab : a ≤ b) (hg : Measurable g) (hB : 0 ≤ B)
    (bg : ∀ p, |g p - c| ≤ B) :
    ∫ p, ind z a p * |sec μ z b g p - sec μ z a g p| ∂ν.prod μ ≤
      2 * B * (mass (ν.prod μ) z b - mass (ν.prod μ) z a) := by
  have h2B : 0 ≤ 2 * B := mul_nonneg zero_le_two hB
  have hd : Measurable fun p => |sec μ z b g p - sec μ z a g p| :=
    continuous_abs.measurable.comp ((measurable_sec μ hz b hg).sub (measurable_sec μ hz a hg))
  have hG : Measurable fun p : W × X => ind z a p * (2 * B * gap μ z a b p.1) :=
    (measurable_ind hz a).mul
      (measurable_const.mul ((measurable_gap μ hz a b).comp measurable_fst))
  have iG : Integrable (fun p : W × X => ind z a p * (2 * B * gap μ z a b p.1)) (ν.prod μ) :=
    integrable_of_abs_le hG (K := 2 * B) fun p => by
      refine (abs_ind_mul_le z a p _).trans ?_
      rw [abs_of_nonneg (mul_nonneg h2B (gap_nonneg μ hz hab p.1))]
      exact mul_le_of_le_one_right h2B (gap_le_one μ z a b p.1)
  have le (p : W × X) : ind z a p * |sec μ z b g p - sec μ z a g p| ≤
      ind z a p * (2 * B * gap μ z a b p.1) :=
    mul_le_mul_of_nonneg_left (abs_sec_sub_le μ hz hab hg bg p) (ind_nonneg z a p)
  have iF : Integrable (fun p => ind z a p * |sec μ z b g p - sec μ z a g p|) (ν.prod μ) :=
    iG.mono' ((measurable_ind hz a).mul hd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        show ‖ind z a p * |sec μ z b g p - sec μ z a g p|‖ ≤
          ind z a p * (2 * B * gap μ z a b p.1)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ind_nonneg z a p) (abs_nonneg _))]
        exact le p)
  have key : ∫ p, ind z a p * (2 * B * gap μ z a b p.1) ∂ν.prod μ =
      2 * B * ∫ w, secMass μ z a w * gap μ z a b w ∂ν := by
    rw [integral_prod _ iG, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    show (∫ y, ind z a (w, y) * (2 * B * gap μ z a b w) ∂μ) =
      2 * B * (secMass μ z a w * gap μ z a b w)
    rw [integral_mul_const, secMass_eq]
    ring
  calc ∫ p, ind z a p * |sec μ z b g p - sec μ z a g p| ∂ν.prod μ
      ≤ ∫ p, ind z a p * (2 * B * gap μ z a b p.1) ∂ν.prod μ := integral_mono iF iG le
    _ = 2 * B * ∫ w, secMass μ z a w * gap μ z a b w ∂ν := key
    _ ≤ 2 * B * (mass (ν.prod μ) z b - mass (ν.prod μ) z a) :=
      mul_le_mul_of_nonneg_left (integral_secMass_mul_gap_le ν μ hz hab) h2B

/-- The averaged variation when the score is at most as spread as a prior mass
coordinate between the two cuts. -/
theorem integral_secMass_mul_gap_le_sub (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (hm : mass (ν.prod μ) z b - mass (ν.prod μ) z a ≤ b - a) :
    ∫ w, secMass μ z a w * gap μ z a b w ∂ν ≤ b - a :=
  (integral_secMass_mul_gap_le ν μ hz hab).trans hm

theorem sec_variation_sub (ν : Measure W) (μ : Measure X) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b) (hg : Measurable g) (hB : 0 ≤ B)
    (bg : ∀ p, |g p - c| ≤ B)
    (hm : mass (ν.prod μ) z b - mass (ν.prod μ) z a ≤ b - a) :
    ∫ p, ind z a p * |sec μ z b g p - sec μ z a g p| ∂ν.prod μ ≤ 2 * B * (b - a) :=
  (sec_variation ν μ hz hab hg hB bg).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg zero_le_two hB))

/-! ### The section law as a measure -/

/-- The law of the redrawn coordinate from the seed `p`. -/
def law (μ : Measure X) (z : W × X → ℝ) (a : ℝ) (p : W × X) : Measure X :=
  if secMass μ z a p.1 = 0 then Measure.dirac p.2
  else ENNReal.ofReal (secMass μ z a p.1)⁻¹ • μ.restrict {y | z (p.1, y) < a}

theorem measurableSet_section (hz : Measurable z) (a : ℝ) (w : W) :
    MeasurableSet {y | z (w, y) < a} :=
  measurableSet_lt (hz.comp (measurable_const.prodMk measurable_id)) measurable_const

theorem secMass_eq_real (μ : Measure X) (hz : Measurable z) (a : ℝ) (w : W) :
    secMass μ z a w = μ.real {y | z (w, y) < a} := by
  rw [secMass_eq, ← integral_indicator_one (measurableSet_section hz a w)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show ind z a (w, y) = Set.indicator {y | z (w, y) < a} (1 : X → ℝ) y
  rw [Set.indicator_apply]
  rfl

/-- Integrals against the section law are the operator `sec`. -/
theorem integral_law (μ : Measure X) (hz : Measurable z) (a : ℝ) (hf : Measurable f)
    (p : W × X) : ∫ y, f (p.1, y) ∂law μ z a p = sec μ z a f p := by
  unfold law sec
  split_ifs with h
  · exact integral_dirac' _ _
      (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  · rw [integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (secMass_nonneg μ z a p.1)),
      ← integral_indicator (measurableSet_section hz a p.1), smul_eq_mul, inv_mul_eq_div]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show Set.indicator {y | z (p.1, y) < a} (fun y => f (p.1, y)) y =
      ind z a (p.1, y) * f (p.1, y)
    rw [Set.indicator_apply]
    by_cases hy : z (p.1, y) < a
    · rw [ite_eq_left (show y ∈ {y | z (p.1, y) < a} from hy), ind, ite_eq_left hy, one_mul]
    · rw [ite_eq_right (show y ∉ {y | z (p.1, y) < a} from hy), ind, ite_eq_right hy, zero_mul]

theorem isProbabilityMeasure_law (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z)
    (a : ℝ) (p : W × X) : IsProbabilityMeasure (law μ z a p) := by
  unfold law
  split_ifs with h
  · infer_instance
  · have hq : 0 < secMass μ z a p.1 := lt_of_le_of_ne (secMass_nonneg μ z a p.1) (Ne.symm h)
    have hr : 0 < (μ {y | z (p.1, y) < a}).toReal := by
      rw [secMass_eq_real μ hz a p.1] at hq; exact hq
    have h0 : μ {y | z (p.1, y) < a} ≠ 0 := (ENNReal.toReal_pos_iff.mp hr).1.ne'
    have ht : μ {y | z (p.1, y) < a} ≠ ⊤ := measure_ne_top μ _
    refine ⟨?_⟩
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, secMass_eq_real μ hz a p.1]
    show ENNReal.ofReal ((μ {y | z (p.1, y) < a}).toReal)⁻¹ * μ {y | z (p.1, y) < a} = 1
    rw [ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal ht]
    exact ENNReal.inv_mul_cancel h0 ht

theorem law_real (μ : Measure X) (hz : Measurable z) (a : ℝ) (p : W × X) {s : Set X}
    (hs : MeasurableSet s) :
    (law μ z a p).real s = sec μ z a (fun q => s.indicator (1 : X → ℝ) q.2) p :=
  (integral_indicator_one hs).symm.trans
    (integral_law μ hz a (f := fun q => s.indicator (1 : X → ℝ) q.2)
      ((measurable_one.indicator hs).comp measurable_snd) p)

/-- **Total variation between the section laws**, at every seed and uniformly
over measurable sets. -/
theorem law_real_sub_le (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (p : W × X) {s : Set X} (hs : MeasurableSet s) :
    |(law μ z b p).real s - (law μ z a p).real s| ≤ gap μ z a b p.1 := by
  have hm : Measurable fun q : W × X => s.indicator (1 : X → ℝ) q.2 :=
    (measurable_one.indicator hs).comp measurable_snd
  have bg : ∀ q : W × X, |s.indicator (1 : X → ℝ) q.2 - 1 / 2| ≤ 1 / 2 := fun q => by
    classical
    rw [Set.indicator_apply]
    split_ifs
    · show |(1:ℝ) - 1 / 2| ≤ 1 / 2
      rw [abs_le]; constructor <;> norm_num
    · rw [abs_le]; constructor <;> norm_num
  have h := abs_sec_sub_le μ hz hab hm bg p
  rw [law_real μ hz b p hs, law_real μ hz a p hs]
  linarith

/-- On sections where the smaller cut has positive mass the bound is attained
by the smaller cut itself. -/
theorem law_real_cut (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (hab : a ≤ b)
    (p : W × X) (ha : secMass μ z a p.1 ≠ 0) :
    (law μ z a p).real {y | z (p.1, y) < a} - (law μ z b p).real {y | z (p.1, y) < a} =
      gap μ z a b p.1 := by
  have hs := measurableSet_section hz a p.1
  have e (t : ℝ) : sec μ z t (fun q => Set.indicator {y | z (p.1, y) < a} (1 : X → ℝ) q.2) p =
      sec μ z t (ind z a) p := by
    unfold sec
    have ep : part μ z t (fun q => Set.indicator {y | z (p.1, y) < a} (1 : X → ℝ) q.2) p.1 =
        part μ z t (ind z a) p.1 :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        show ind z t (p.1, y) * Set.indicator {y | z (p.1, y) < a} (1 : X → ℝ) y =
          ind z t (p.1, y) * ind z a (p.1, y)
        rw [Set.indicator_apply]; rfl)
    have e0 : Set.indicator {y | z (p.1, y) < a} (1 : X → ℝ) p.2 = ind z a p := by
      rw [Set.indicator_apply]; rfl
    rw [ep]
    beta_reduce
    rw [e0]
  rw [law_real μ hz a p hs, law_real μ hz b p hs, e a, e b]
  exact sec_ind_sub μ hz hab p ha

end ParticleReview.Pool
