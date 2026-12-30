module

public import ParticleSectionMaxRecord
import Mathlib.MeasureTheory.Integral.Pi

/-! # Centred innovations of a direct row

The event mean integrates out the fresh order, parent slot and draw.
All earlier event means are functions of the recorded clouds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Real
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n k : ℕ} {u : ℝ}

def directPrediction (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    {n : ℕ} (Y : Label n → X) :=
  ∫ e, f (freshBirth z F Y e) ∂directEventLaw μ n

def source (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :=
  recordSum z f (Slice.past z F j ζ) - population n * (∫ x, f x ∂ρ) -
    ∑ i ∈ Finset.range j, directPrediction μ z F f (Slice.past z F i ζ).2

theorem measurable_directPrediction (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (n : ℕ) :
    Measurable (directPrediction (n := n) μ z F f) :=
  ((hf.comp (measurable_freshBirth hz hF n)).stronglyMeasurable.integral_prod_right'
    (ν := directEventLaw μ n)).measurable

omit [MeasurableSpace X] in
theorem abs_directPrediction_le (z : X → ℝ) (F : ℝ → X → Ω → X)
    (hb : ∀ x, |f x| ≤ 1) (Y : Label n → X) : |directPrediction μ z F f Y| ≤ 1 := by
  simpa [directPrediction] using norm_integral_le_of_norm_le_const (μ := directEventLaw μ n)
    (f := fun e => f (freshBirth z F Y e)) (C := 1) (ae_of_all _ fun e => hb _)

def pastSource (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    {n k : ℕ} (v : Slice.Past X n k) :=
  recordSum z f v - population n * (∫ x, f x ∂ρ) -
    ∑ i, directPrediction μ z F f (v.1 i).1

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem source_eq_pastSource (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (k : ℕ) (ζ : DirectNoise X Ω n) :
    source ρ μ z F f k ζ = pastSource ρ μ z F f (Slice.past z F k ζ) := by
  unfold source pastSource
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

omit [IsProbabilityMeasure ρ] in
theorem measurable_pastSource (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (n k : ℕ) :
    Measurable (pastSource (n := n) (k := k) ρ μ z F f) :=
  ((recordSum_measurable hz hf n k).sub measurable_const).sub
    (Finset.measurable_fun_sum _ fun _ _ =>
      (measurable_directPrediction μ hz hF hf n).comp measurable_fst.eval.fst)

theorem abs_pastSource_le (z : X → ℝ) (F : ℝ → X → Ω → X)
    (hb : ∀ x, |f x| ≤ 1) (v : Slice.Past X n k) :
    |pastSource ρ μ z F f v| ≤ 2 * (population n + k) := by
  have hi : |∫ x, f x ∂ρ| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := 1) (ae_of_all _ hb)
  have hr : |recordSum z f v| ≤ (population n+k)*1 :=
    (abs_add_le ..).trans ((add_le_add (Finset.abs_sum_le_sum_abs ..)
      (Finset.abs_sum_le_sum_abs ..)).trans (recordSum_le z (f := fun x => |f x|) hb v))
  have hp : |∑ i, directPrediction μ z F f (v.1 i).1| ≤ k := by
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum fun i _ => abs_directPrediction_le μ z F hb (v.1 i).1).trans_eq ?_)
    simp
  unfold pastSource
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add hr (show _ ≤ population n * 1 from ?_))) hp).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ population n by unfold population; positivity)]
    exact mul_le_mul_of_nonneg_left hi (by unfold population; positivity)
  · ring

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] in
theorem source_succ (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (k : ℕ) (ζ : DirectNoise X Ω n) :
    source ρ μ z F f (k+1) ζ = source ρ μ z F f k ζ +
      (f (freshBirth z F (Slice.past z F k ζ).2 (ζ.2 k)) -
        directPrediction μ z F f (Slice.past z F k ζ).2) := by
  unfold source
  rw [recordSum_succ,Finset.sum_range_succ,
    show eventBirth z F n k ζ = freshBirth z F (Slice.past z F k ζ).2 (ζ.2 k) from rfl]
  ring

/-- Apply Taylor to the uncentred test, then remove its mean exactly. -/
theorem centered_exp_le (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : |u| ≤ 1) :
    (∫ x, exp (u * (f x - ∫ y, f y ∂ρ)) ∂ρ) ≤ exp (u^2) := by
  have hi : Integrable f ρ := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
  have he : (∫ x, exp (u * f x) ∂ρ) ≤ exp (u^2 + u * ∫ y, f y ∂ρ) := by
    refine le_trans (b := ∫ x, (u^2 + u * f x) + 1 ∂ρ) ?_ ?_
    · refine integral_mono_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
        (((integrable_const _).add (hi.const_mul _)).add (integrable_const _))
        (ae_of_all _ fun x => ?_)
      have h : |u * f x| ≤ |u| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb x)
      have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs,sq_abs] at hs
      linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le (h.trans hu))).2]
    · have hj : Integrable (fun x => u^2 + u * f x) ρ := (integrable_const _).add (hi.const_mul _)
      rw [integral_add hj (integrable_const _),
        integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
        integral_const,integral_const,probReal_univ,one_smul,one_smul]
      exact add_one_le_exp _
  simp_rw [mul_sub,exp_sub]
  rw [integral_div,div_le_iff₀ (exp_pos _),← exp_add]
  exact he

theorem source_exp_zero (z : X → ℝ) (F : ℝ → X → Ω → X) (n : ℕ)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hu : |u| ≤ 1) :
    (∫ ζ, exp (u * source ρ μ z F f 0 ζ) ∂directLaw ρ μ n) ≤ exp (population n * u^2) := by
  let g (x) := exp (u * (f x - ∫ y, f y ∂ρ))
  have he (ζ : DirectNoise X Ω n) :
      exp (u * source ρ μ z F f 0 ζ) = ∏ i, g (ζ.1 i) := by
    simp only [source,recordSum,Finset.univ_eq_empty,Finset.sum_empty,add_zero,Finset.range_zero,
      sub_zero,g,← exp_sum,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    simp [Label,population]
    exact Or.inl rfl
  simp_rw [he]
  change (∫ ζ, (fun Y : Label n → X => ∏ i, g (Y i)) ζ.1 ∂
    (Measure.pi fun _ : Label n => ρ).prod (Measure.infinitePi fun _ : ℕ => directEventLaw μ n)) ≤ _
  rw [integral_fun_fst (fun Y : Label n → X => ∏ i, g (Y i)),
    integral_fintype_prod_eq_pow g,probReal_univ,one_smul]
  refine (pow_le_pow_left₀ (integral_nonneg fun x => (exp_pos _).le)
    (centered_exp_le ρ hf hb hu) _).trans_eq ?_
  rw [← exp_nat_mul]
  simp [population,Label]

end ParticleReview.Growing
