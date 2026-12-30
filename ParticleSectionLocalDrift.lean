module

public import ParticleSectionConcentration
public import ParticleSectionFlat
public import ParticleSectionDyadic

/-! # Local drift for a fixed test

Keep the test in the strip integral. Summing this bound over events
before taking a maximum over tests permits the use of strip overlap
with the prior absolute mean of each test separately.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {n i : ℕ}
    {t : Slice.Past X n i} {B H w : ℝ} {c : SectionCell n}

omit [IsProbabilityMeasure π] in
/-- The two strict cuts differ only within the closed strip about the reference cut. -/
theorem strict_integral_local (hz : Measurable z) (hf : Integrable f π)
    {a r : ℝ} (hw : |a - r| ≤ w) :
    |(∫ x in {x | z x < a}, f x ∂π) - ∫ x in {x | z x < r}, f x ∂π| ≤
      ∫ x in {x | |z x - r| ≤ w}, |f x| ∂π := by
  have ha : MeasurableSet {x | z x < a} := measurableSet_lt hz measurable_const
  have hr : MeasurableSet {x | z x < r} := measurableSet_lt hz measurable_const
  have hs : MeasurableSet {x | |z x - r| ≤ w} :=
    measurableSet_le (continuous_abs.measurable.comp (hz.sub_const _)) measurable_const
  rw [← integral_indicator ha,← integral_indicator hr,← integral_indicator hs,
    ← integral_sub (hf.indicator ha) (hf.indicator hr)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hf.indicator ha).sub (hf.indicator hr)).abs (hf.abs.indicator hs) fun x => ?_)
  obtain ⟨hl,hu⟩ := abs_le.mp hw
  by_cases hx : |z x - r| ≤ w
  · simp only [Set.indicator,Set.mem_ofPred_eq,hx,ite_true]
    split_ifs <;> simp
  · have he : z x < a ↔ z x < r := by
      constructor <;> intro h <;> by_contra h' <;> apply hx <;> rw [abs_le] <;>
        constructor <;> linarith
    simp [Set.indicator,he,hx]

theorem SectionRun.local_drift (S : SectionRun π μ ν D Q z F)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (ho : PastOrdered z t) (hg : MeshGood D Q z t B) (o : OrderCode n)
    (hi : cut z t.2 o ∈ Icc (leftEdge c) (rightEdge c))
    (hw : |leftEdge c - radius n i| ≤ w) (hj : (i:ℝ) / population n ≤ H) :
    |directPrediction μ z F f t.2 - inflow π z n i f| ≤
      |recordSum z (maskedStep D Q z (leftEdge c) f) t -
        fluid π z n i (maskedStep D Q z (leftEdge c) f)| / population n +
      ((1+5*B) / population n + Real.exp (2*H) * w^2) +
      Real.exp H * (∫ x in {x | |z x - radius n i| ≤ w}, |f x| ∂π) := by
  let N := population n
  let r := radius n i
  let g := maskedStep D Q z (leftEdge c) f
  let p := directPrediction μ z F f t.2
  let R := recordSum z g t
  let L := fluid π z n i g
  let I (a : ℝ) := ∫ x in {x | z x < a}, f x ∂π
  have hn : 0 < N := by unfold N population; positivity
  have hp : |p - R / N| ≤ (1+5*B) / N := by
    rw [← mul_div_cancel_left₀ p hn.ne',← sub_div,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hg.predict ho S.rank S.draw S.law o hi hf hb) hn.le
  have hl : |L / N - I (leftEdge c) / r| ≤ Real.exp (2*H) * w^2 := by
    have he := fluid_maskedStep_flat S.joint S.rank S.uniform hf hb (leftEdge_mem_unit c) hj
    rw [show I (leftEdge c) / r = (N / r * I (leftEdge c)) / N by
      rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hn.ne'],
      ← sub_div,abs_div,abs_of_pos hn,div_le_iff₀' hn,← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 2)
      (mul_nonneg hn.le (Real.exp_pos _).le))
  have hI : |I (leftEdge c) / r - I r / r| ≤
      Real.exp H * (∫ x in {x | |z x - radius n i| ≤ w}, |f x| ∂π) := by
    have hfi : Integrable f π := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb)
    rw [← sub_div,abs_div,abs_of_pos (radius_pos n i),div_eq_inv_mul]
    exact mul_le_mul ((inv_radius_le_exp n i).trans (Real.exp_le_exp.mpr hj))
      (strict_integral_local S.rank hfi hw) (abs_nonneg _) (Real.exp_pos _).le
  change |p - I r / r| ≤ |R - L| / N + _ + _
  refine (abs_sub_le _ (I (leftEdge c) / r) _).trans (add_le_add ?_ hI)
  have hr : |R / N - L / N| = |R - L| / N := by rw [← sub_div,abs_div,abs_of_pos hn]
  exact (abs_sub_le _ (L / N) _).trans
    ((add_le_add ((abs_sub_le _ (R / N) _).trans (add_le_add hp hr.le)) hl).trans_eq (by ring))

end ParticleReview.Growing
