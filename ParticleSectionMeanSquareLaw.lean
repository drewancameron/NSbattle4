module

public import ParticleSectionMeanSquareLimit
public import ParticleSectionMeanSquareProjection
public import ParticleSectionMeanSquareTransfer
import all ParticleSectionResponseScale

/-! # The deterministic projection in mean square

The projection and the actual scaled completed total use the same noise.
We restore the input scale before stating both the mean-square approximation
and the first two moments. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ} {p : ℕ}
    {f : X → ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- Equation (6) in mean square, including square integrability on every row. -/
theorem total_projection_L2 (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let G := sectionBackwardCurve D Q z f H
    let Y := fun n (ζ : DirectNoise X Ω n) =>
      sectionReport π z F f (NestedSampling.completed n H) ζ -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ
    (∀ n, Integrable (fun ζ => (Y n ζ)^2) (directLaw π μ n)) ∧
    Tendsto (fun n => ∫ ζ, (Y n ζ)^2 ∂directLaw π μ n) atTop (𝓝 0) := by
  obtain ⟨c,B,K,G,hc,E,he,hm,_,_,hg⟩ := section_scaled_curve D Q S.rank hH hf hb
  obtain ⟨hi,ht⟩ := S.projection_square E he hm
  let g (x) := f x / c
  have hf' : (fun x => c * g x) = f := funext fun x => mul_div_cancel₀ _ hc.ne'
  have ha : sectionCurve (sectionBackwardCurve D Q z f H) =
      (fun n i x => c * sectionCurve G n i x) := by rw [hg]; rfl
  have h0 : sectionBackwardCurve D Q z f H 0 = (fun x => c * G 0 x) := by rw [hg]
  intro G' Y
  have eq (n) (ζ : DirectNoise X Ω n) :
      (Y n ζ)^2 = c^2 * (sectionReport π z F g (NestedSampling.completed n H) ζ -
        sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ)^2 := by
    unfold Y G'
    rw [ha,h0,scale_projection,← hf',sectionReport_const_mul,← mul_sub,mul_pow]
  simp_rw [eq]
  refine ⟨fun n => (hi n).const_mul _,?_⟩
  simp_rw [integral_const_mul]
  simpa only [mul_zero] using ht.const_mul (c^2)

/-- The joint driving process need not be independent of the initial cloud.
Centring at the pre-event filtration suffices for the second moment. -/
theorem backward_second (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let G := sectionBackwardCurve D Q z f H
    let P := fun n (ζ : DirectNoise X Ω n) =>
      sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ
    (∀ n, MemLp (P n) 2 (directLaw π μ n) ∧ (∫ ζ, P n ζ ∂directLaw π μ n) = 0) ∧
    Tendsto (fun n => ∫ ζ, (P n ζ)^2 ∂directLaw π μ n) atTop
      (𝓝 (sectionResponseVariance π D Q z f H)) := by
  obtain ⟨c,B,K,G,_,E,_,hm,hu,hl,hg⟩ := section_scaled_curve D Q S.rank hH hf hb
  have hk := E.nonneg
  obtain ⟨hi,ht⟩ := S.projection_second hH hm hu (by positivity : 0 ≤ 1+K) hl
  have ha : sectionCurve (sectionBackwardCurve D Q z f H) =
      (fun n i x => c * sectionCurve G n i x) := by rw [hg]; rfl
  have h0 : sectionBackwardCurve D Q z f H 0 = (fun x => c * G 0 x) := by rw [hg]
  simp only [ha,h0,scale_projection,mul_pow,integral_const_mul]
  refine ⟨fun n => ⟨(hi n).1.const_mul _,by rw [(hi n).2,mul_zero]⟩,?_⟩
  rw [sectionResponseVariance,hg,section_variance_scale]
  exact ht.const_mul _

theorem report_at_memLp {f : X → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    {J : ∀ n, DirectNoise X Ω n → ℕ} (hm : ∀ n, Measurable (J n)) (n : ℕ) :
    MemLp (fun ζ => sectionReport π z F f (J n ζ) ζ) 2 (directLaw π μ n) := by
  obtain ⟨C,hC⟩ := hb
  have hi : MemLp (fun ζ => History.total z f n (J n ζ) (directHistory z F n ζ))
      2 (directLaw π μ n) :=
    .of_bound (measurable_row_total S.rank S.draw hf (hm n)).aestronglyMeasurable C
      (ae_of_all _ fun ζ => Slice.total_bound hC z (directHistory z F n ζ) (J n ζ))
  exact (hi.sub (memLp_const _)).const_mul _

theorem report_memLp (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (n j : ℕ) :
    MemLp (fun ζ => sectionReport π z F f j ζ) 2 (directLaw π μ n) :=
  S.report_at_memLp hf hb (J := fun _ _ => j) (fun _ => measurable_const) n

theorem report_moments (hH : 0 ≤ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    let T := fun n (ζ : DirectNoise X Ω n) => sectionReport π z F f (NestedSampling.completed n H) ζ
    Tendsto (fun n => ∫ ζ, T n ζ ∂directLaw π μ n) atTop (𝓝 0) ∧
    Tendsto (fun n => variance (T n) (directLaw π μ n)) atTop
      (𝓝 (sectionResponseVariance π D Q z f H)) := by
  obtain ⟨hi,ht⟩ := S.backward_second hH hf hb
  exact section_square_transfer hi ht
    (fun n => S.report_memLp hf hb n (NestedSampling.completed n H))
    (S.total_projection_L2 hH hf hb).2

end SectionRun
end ParticleReview.Growing
