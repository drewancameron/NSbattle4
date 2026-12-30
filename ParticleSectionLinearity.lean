module

public import ParticleSectionNoise

/-! # Linearity of the centred source in its mark

The record sum, prior mean and event predictions are linear in the mark.
Scaling needs no integrability.  Addition uses bounded measurable marks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

omit [MeasurableSpace X] in
theorem recordSum_add (z f g : X → ℝ) {n k : ℕ} (t : Slice.Past X n k) :
    recordSum z (fun x => f x + g x) t = recordSum z f t + recordSum z g t := by
  simp only [recordSum,Finset.sum_add_distrib]
  ring

omit [MeasurableSpace X] in
theorem recordSum_const_mul (z f : X → ℝ) (c : ℝ) {n k : ℕ} (t : Slice.Past X n k) :
    recordSum z (fun x => c * f x) t = c * recordSum z f t := by
  simp only [recordSum,← Finset.mul_sum]
  ring

omit [MeasurableSpace X] in
theorem directPrediction_const_mul (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (c : ℝ) {n : ℕ} (Y : Label n → X) :
    directPrediction μ z F (fun x => c * f x) Y = c * directPrediction μ z F f Y := by
  simp only [directPrediction]
  exact integral_const_mul ..

theorem integrable_freshBirth (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f : X → ℝ} (hf : Measurable f) {a : ℝ} (hb : ∀ x, |f x| ≤ a)
    {n : ℕ} (Y : Label n → X) :
    Integrable (fun e => f (freshBirth z F Y e)) (directEventLaw μ n) := by
  have hm : Measurable (fun e : DirectEvent Ω n => f (freshBirth z F Y e)) :=
    hf.comp ((measurable_freshBirth hz hF n).comp measurable_prodMk_left)
  exact .of_bound hm.aestronglyMeasurable a (ae_of_all _ fun e => hb _)

theorem directPrediction_add (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f g : X → ℝ} {a b : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ a)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ b) {n : ℕ} (Y : Label n → X) :
    directPrediction μ z F (fun x => f x + g x) Y =
      directPrediction μ z F f Y + directPrediction μ z F g Y := by
  simp only [directPrediction]
  exact integral_add (integrable_freshBirth μ hz hF hf hb Y)
    (integrable_freshBirth μ hz hF hg hc Y)

/-- Scaling the mark scales the source, with no hypothesis on the mark. -/
theorem source_const_mul (π : Measure X) (μ : Measure Ω) (z : X → ℝ)
    (F : ℝ → X → Ω → X) (f : X → ℝ) (c : ℝ) {n : ℕ} (j : ℕ)
    (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun x => c * f x) j ζ = c * source π μ z F f j ζ := by
  unfold source
  rw [recordSum_const_mul,integral_const_mul]
  simp_rw [directPrediction_const_mul]
  rw [← Finset.mul_sum]
  ring

theorem source_zero_mark (π : Measure X) (μ : Measure Ω) (z : X → ℝ)
    (F : ℝ → X → Ω → X) {n : ℕ} (j : ℕ) (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun _ => 0) j ζ = 0 := by
  have h := source_const_mul π μ z F (fun _ => (0 : ℝ)) 0 j ζ
  simpa using h

theorem source_neg (π : Measure X) (μ : Measure Ω) (z : X → ℝ)
    (F : ℝ → X → Ω → X) (f : X → ℝ) {n : ℕ} (j : ℕ)
    (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun x => -f x) j ζ = -source π μ z F f j ζ := by
  have h := source_const_mul π μ z F f (-1) j ζ
  simpa using h

/-- The source is additive on bounded measurable marks. -/
theorem source_add (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f g : X → ℝ} {a b : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ a)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ b) {n : ℕ} (j : ℕ)
    (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun x => f x + g x) j ζ =
      source π μ z F f j ζ + source π μ z F g j ζ := by
  have hfi : Integrable f π := .of_bound hf.aestronglyMeasurable a (ae_of_all _ hb)
  have hgi : Integrable g π := .of_bound hg.aestronglyMeasurable b (ae_of_all _ hc)
  unfold source
  rw [recordSum_add,integral_add hfi hgi]
  simp_rw [directPrediction_add μ hz hF hf hb hg hc]
  rw [Finset.sum_add_distrib]
  ring

theorem source_sub (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f g : X → ℝ} {a b : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ a)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ b) {n : ℕ} (j : ℕ)
    (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun x => f x - g x) j ζ =
      source π μ z F f j ζ - source π μ z F g j ζ := by
  have h : (fun x => f x - g x) = fun x => f x + -g x := by
    funext x
    ring
  rw [h,source_add π μ hz hF hf hb (g := fun x => -g x) hg.neg (b := b)
      (fun x => by simpa using hc x) j ζ,
    source_neg π μ z F g j ζ]
  ring

/-- Affine combinations of bounded measurable marks. -/
theorem source_linear (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f g : X → ℝ} {a b : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ a)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ b) (c e : ℝ) {n : ℕ} (j : ℕ)
    (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun x => c * f x + e * g x) j ζ =
      c * source π μ z F f j ζ + e * source π μ z F g j ζ := by
  rw [source_add π μ hz hF (hf.const_mul c) (a := |c| * a)
      (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c))
      (hg.const_mul e) (b := |e| * b)
      (fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg e)) j ζ,
    source_const_mul π μ z F f c j ζ,source_const_mul π μ z F g e j ζ]

/-- Half the difference of two unit marks is a unit mark with half the source difference. -/
theorem source_half (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {z : X → ℝ} {F : ℝ → X → Ω → X} (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    {f g : X → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) {n : ℕ} (j : ℕ)
    (ζ : Pool.DirectNoise X Ω n) :
    source π μ z F (fun x => (f x - g x) / 2) j ζ =
      (source π μ z F f j ζ - source π μ z F g j ζ) / 2 := by
  have h : (fun x => (f x - g x) / 2) = fun x => (1/2 : ℝ) * (f x - g x) := by
    funext x
    ring
  rw [h,source_const_mul π μ z F (fun x => f x - g x) (1/2) j ζ,
    source_sub π μ hz hF hf hb hg hc j ζ]
  ring

omit [MeasurableSpace X] in
/-- The half difference of two unit marks is again a unit mark. -/
theorem abs_half_sub_le {f g : X → ℝ} (hb : ∀ x, |f x| ≤ 1) (hc : ∀ x, |g x| ≤ 1)
    (x : X) : |(f x - g x) / 2| ≤ 1 := by
  rw [abs_le]
  have h1 := abs_le.mp (hb x)
  have h2 := abs_le.mp (hc x)
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

end ParticleReview.Growing
