module

public import ParticleSectionLimit
public import ParticleSectionLinearity
public import ParticleSectionPrimitiveUnique

/-! # Removing the common normalisation from the response

Both terms of the deviation are linear in the mark even at a null
section. The realised event index stays fixed. The initial variance
and the time integral of the conditional variance scale quadratically.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} {μ : Measure Ω}
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {G : ℝ → X → ℝ} {J : ∀ n, DirectNoise X Ω n → ℕ}

theorem section_variance_scale (π : Measure X) (z : X → ℝ) (H : ℝ) (G : ℝ → X → ℝ) (c : ℝ) :
    variance (fun x => c * G 0 x) π + curveVariance π z H (fun t x => c * G t x) =
      c^2 * (variance (G 0) π + curveVariance π z H G) := by
  have he (s : ℝ) : sectionVarAt π z (fun x => c * G s x) s =
      c^2 * sectionVarAt π z (G s) s := by
    unfold sectionVarAt
    simp only [mul_pow]
    rw [integral_const_mul,integral_const_mul]
    ring
  rw [variance_const_mul,mul_add]
  unfold curveVariance
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]

private theorem scale_fluid (π : Measure X) (z f : X → ℝ) (n j : ℕ) (c : ℝ) :
    fluid π z n j (fun x => c * f x) = c * fluid π z n j f := by
  unfold fluid inflow
  simp_rw [integral_const_mul,mul_div_assoc,← Finset.mul_sum]
  ring

private theorem scale_deviation (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z f : X → ℝ) (a c : ℝ) {n j : ℕ}
    (t : Slice.Past X n j) :
    sectionDeviation π D Q z (fun x => c * f x) a t =
      c * sectionDeviation π D Q z f a t := by
  unfold sectionDeviation
  rw [funext (maskedStep_const_mul D Q z a f c),show (fun x => if z x < a then c * f x else 0) =
    (fun x => c * (if z x < a then f x else 0)) by funext x; split <;> simp]
  simp only [recordSum_const_mul,scale_fluid,mul_sub]

omit [MeasurableSpace Ω] in
private theorem scale_discount (π : Measure X) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ)
    (c : ℝ) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :
    discountDeviation π D Q z F (fun x => c * f x) j ζ =
      c * discountDeviation π D Q z F f j ζ := by
  unfold discountDeviation
  rw [← mul_div_assoc,Finset.mul_sum]
  exact congrArg (fun r => r / Real.sqrt (population n)) (Finset.sum_congr rfl fun i _ => by
    rw [scale_deviation,mul_left_comm])

private theorem scale_projection (π : Measure X) (μ : Measure Ω) (z : X → ℝ)
    (F : ℝ → X → Ω → X) (f : X → ℝ) (g : ℕ → ℕ → X → ℝ)
    (c : ℝ) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :
    sectionProjection π μ z F (fun x => c * f x) (fun n i x => c * g n i x) j ζ =
      c * sectionProjection π μ z F f g j ζ := by
  have hi (i : ℕ) : sectionInnovation μ z F (fun x => c * g n i x) i ζ =
      c * sectionInnovation μ z F (g n i) i ζ := by
    rw [sectionInnovation,sectionInnovation,directPrediction_const_mul,mul_sub]
  unfold sectionProjection sectionInitial
  simp_rw [hi,← Finset.mul_sum,integral_const_mul]
  ring

/-- A positive rescaling of both marks multiplies the response residual
on each stream by the same number, for every choice of event index. -/
theorem SectionResponse.const_mul (h : SectionResponse π μ D Q z F f G J) {c : ℝ} (hc : 0 < c) :
    SectionResponse π μ D Q z F (fun x => c * f x) (fun t x => c * G t x) J := by
  intro ε hε
  have hd : discounted (fun x => c * f x) = (fun n i x => c * discounted f n i x) := by
    funext n i x
    exact mul_left_comm _ _ _
  have hg : sectionCurve (fun t x => c * G t x) = (fun n i x => c * sectionCurve G n i x) := rfl
  refine (h (ε / c) (div_pos hε hc)).congr fun n => ?_
  congr 1
  ext ζ
  simp only [Set.mem_ofPred_eq]
  rw [hd,hg,scale_projection,scale_projection,scale_discount,← mul_add,← mul_sub,
    abs_mul,abs_of_pos hc,div_le_iff₀' hc]

end ParticleReview.Growing
