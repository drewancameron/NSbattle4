module

public import ParticleLocationMove
public import ParticleLocationShell

/-! # Uniform variation of the normalized location density

On common support the determinant controls the density difference.
Elsewhere we integrate a constant on the thin set of changed decisions.
The mass of the truncation set in the normalized weight cancels the
inverse mass in the conditional prior, uniformly in the seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace ParticleReview.Location
open Gate CurvedRidge
variable {A : Set (ℝ × ℝ)}

theorem measurable_weight (A : Set (ℝ × ℝ)) :
    Measurable fun z : Shape × (ℝ × ℝ) × ℝ × ℝ => weight A z.1 z.2.1 z.2.2 := by
  have hs : MeasurableSet {z : Shape × (ℝ × ℝ) × ℝ × ℝ | z.2.2 - z.2.1 ∈ region z.1} := by
    have hm : Measurable fun z : Shape × (ℝ × ℝ) × ℝ × ℝ => (z.1,z.2.2 - z.2.1) :=
      measurable_fst.prodMk (measurable_snd.snd.sub measurable_snd.fst)
    exact measurableSet_lt (continuous_joint_level.measurable.comp hm) measurable_const
  unfold weight
  refine Measurable.ite hs ?_ measurable_const
  exact ((continuous_det.measurable.comp measurable_fst).const_mul _).div_const _

theorem weight_symm (A : Set (ℝ × ℝ)) (p : Shape) (x y : ℝ × ℝ) :
    weight A p x y = weight A p y x := by
  have he : level p (y-x) = level p (x-y) := by rw [← level_neg,neg_sub]
  have h : y-x ∈ region p ↔ x-y ∈ region p := by simp only [region,mem_ofPred_eq,he]
  by_cases hy : y-x ∈ region p
  · simp only [weight,ite_eq_left hy,ite_eq_left (h.mp hy)]
  simp only [weight,ite_eq_right hy,ite_eq_right (mt h.mpr hy)]

theorem weight_bounds (A : Set (ℝ × ℝ)) (p : Shape) (x y : ℝ × ℝ) :
    0 ≤ weight A p x y ∧ weight A p x y ≤ prior.real A * 4 / volume.real disc := by
  have ha : 0 ≤ prior.real A := measureReal_nonneg
  unfold weight
  split
  · exact ⟨div_nonneg (mul_nonneg ha (det_pos p).le) disc_pos.le,
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (det_bounds p).2 ha) disc_pos.le⟩
  exact ⟨le_rfl,div_nonneg (mul_nonneg ha (by norm_num)) disc_pos.le⟩

theorem weight_change (A : Set (ℝ × ℝ)) (p q : Shape) (x y : ℝ × ℝ) :
    |weight A p x y - weight A q x y| ≤ 5 * dist p q / volume.real disc +
      (changeSet p q x).indicator (fun _ => prior.real A * 4 / volume.real disc) y := by
  have hd := disc_pos
  by_cases hy : y ∈ changeSet p q x
  · rw [indicator_of_mem hy]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    obtain ⟨hp,hp'⟩ := weight_bounds A p x y
    obtain ⟨hq,hq'⟩ := weight_bounds A q x y
    exact abs_le.mpr ⟨by linarith only [hp,hq'],by linarith only [hq,hp']⟩
  rw [indicator_of_notMem hy,add_zero]
  have he : y-x ∈ region p ↔ y-x ∈ region q := not_not.mp hy
  unfold weight
  by_cases h : y-x ∈ region q
  · rw [ite_eq_left (he.mpr h),ite_eq_left h,← sub_div,← mul_sub,abs_div,abs_mul,
      abs_of_pos hd,abs_of_nonneg measureReal_nonneg]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) measureReal_le_one).trans (det_lip p q)) hd.le
  rw [ite_eq_right (mt he.mp h),ite_eq_right h,sub_self,abs_zero]
  positivity

/-- Uniform in all positive-mass truncations, with no boundary assumption. -/
theorem weight_variation (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (p q : Shape) (x : ℝ × ℝ) :
    (∫ y, |weight A p x y - weight A q x y| ∂restricted A) ≤
      2565 / volume.real disc * dist p q := by
  let := restricted_probability ha
  have hd := disc_pos
  have hs := measurable_changeSet p q x
  have hi : Integrable (fun _ => 5 * dist p q / volume.real disc) (restricted A) :=
    integrable_const _
  have hj := (integrable_const (μ := restricted A)
    (prior.real A * 4 / volume.real disc)).indicator hs
  refine (integral_mono_of_nonneg (ae_of_all _ fun y => abs_nonneg _) (hi.add hj)
    (ae_of_all _ (weight_change A p q x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const,probReal_univ,one_smul,
    integral_indicator hs,setIntegral_const,smul_eq_mul]
  have hm : (restricted A).real (changeSet p q x) ≤ (prior.real A)⁻¹ * (640 * dist p q) :=
    (Hard.truncated_domination hA _).trans
      (mul_le_mul_of_nonneg_left (change_bound p q x) (by positivity))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))).trans_eq ?_
  field_simp
  ring

theorem disc_le_four : volume.real disc ≤ 4 := by
  refine (measureReal_mono (s₁ := disc) ?_ Hard.box_finite).trans_eq Hard.box_volume
  intro x hx
  change x.1 ^ 2 + x.2 ^ 2 < 1/4 at hx
  change (-1 ≤ x.1 ∧ -1 ≤ x.2) ∧ (x.1 ≤ 1 ∧ x.2 ≤ 1)
  constructor <;> constructor <;> linarith only [hx,sq_nonneg x.1,sq_nonneg x.2,
    sq_nonneg (x.1 - 1),sq_nonneg (x.1 + 1),sq_nonneg (x.2 - 1),sq_nonneg (x.2 + 1)]

/-- The same density envelope and Lipschitz constant work for every
measurable truncation of positive prior mass. -/
def ellipse (hA : MeasurableSet A) (ha : 0 < prior.real A) :
    Family (ℝ × ℝ) (restricted A) where
  w := weight A
  measurable := measurable_weight A
  symm := weight_symm A
  nonneg p x y := (weight_bounds A p x y).1
  bound := 4 / volume.real disc
  one_le := (one_le_div disc_pos).mpr disc_le_four
  le p x y := (weight_bounds A p x y).2.trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by norm_num) measureReal_le_one)
      disc_pos.le)
  mass := weight_mass hA ha
  lip := 2565 / volume.real disc
  pos := div_pos (by norm_num) disc_pos
  variation := weight_variation hA ha

end ParticleReview.Location
