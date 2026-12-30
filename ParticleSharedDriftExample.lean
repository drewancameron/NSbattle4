module

public import ParticleSharedDriftEndpoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # A shared coin of random bias

The auxiliary draw w is uniform and independent of the seed. Given w,
every candidate equals 1/4 with probability w and 3/4 otherwise. The
score is positive below 1/2 and the rank is the identity. At cuts in
(1/4, 3/4] the section mass is exactly w, so it has no positive lower
bound. At cuts up to 1/4 every section is null and the seed is kept.
The averaged positive section mass is 1/2 at every seed, which gives the
waiting bound with rate m/(2(m+1)) for any initial law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Shared.Coin
open Pool Slice

def score (y : ℝ) : ℝ := if y < 1/2 then 1 else 0

def flip (w u : ℝ) : ℝ := if u < w then 1/4 else 3/4

theorem measurable_score : Measurable score :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    measurable_const

theorem measurable_flip : Measurable (Function.uncurry flip) :=
  Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    measurable_const

theorem score_pos_iff (y : ℝ) : 0 < score y ↔ y < 1/2 := by
  unfold score
  split
  next h => exact iff_of_true one_pos h
  next h => exact iff_of_false (lt_irrefl 0) h

/-- The law of one candidate given the shared bias. -/
def sections : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ Kernel.const ℝ unitDraw).map (Function.uncurry flip)

instance : IsMarkovKernel sections := Kernel.IsMarkovKernel.map _ measurable_flip

theorem sections_apply (w : ℝ) : sections w = unitDraw.map (flip w) := by
  rw [sections,Kernel.map_apply _ measurable_flip,Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,
    Measure.map_map measurable_flip measurable_prodMk_left]
  rfl

/-- Cuts between the two candidate values have section mass equal to the
bias, which is arbitrarily small. -/
theorem section_mass {w a : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (ha : a ∈ Ioc (1/4:ℝ) (3/4)) :
    (sections w).real {y | y < a} = w := by
  have he : flip w ⁻¹' {y | y < a} = Iio w := by
    ext u
    by_cases h : u < w
    · simpa [flip,h] using ha.1
    · simpa [flip,h] using ha.2
  have hm : MeasurableSet {y : ℝ | y < a} := measurableSet_Iio
  rw [sections_apply,measureReal_def,Measure.map_apply measurable_flip.of_uncurry_left hm,he,
    Mix.coin_true ⟨w,hw⟩,ENNReal.toReal_ofReal hw.1]

/-- Cuts at or below the lower candidate value have null sections for
every bias. -/
theorem section_null (w : ℝ) {a : ℝ} (ha : a ≤ 1/4) : sections w {y | y < a} = 0 := by
  have he : flip w ⁻¹' {y | y < a} = ∅ := by
    ext u
    by_cases h : u < w
    · simpa [flip,h] using ha
    · simpa [flip,h] using ha.trans (by norm_num)
  have hm : MeasurableSet {y : ℝ | y < a} := measurableSet_Iio
  rw [sections_apply,Measure.map_apply measurable_flip.of_uncurry_left hm,he,measure_empty]

theorem dominated :
    (∫ w, (sections w).real {y | 0 < score y} ∂unitDraw) = 1/2 := by
  have hs : {y | 0 < score y} = {y : ℝ | y < 1/2} := by
    ext y
    exact score_pos_iff y
  have he : (fun w => (sections w).real {y | 0 < score y}) =ᵐ[unitDraw] fun w => w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [hs]
    exact section_mass (Ioo_subset_Icc_self hw) ⟨by norm_num,by norm_num⟩
  rw [integral_congr_ae he,unitDraw,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,integral_id]
  norm_num

/-- Fixed-row waiting bound and almost sure hits for the pool sharing the
coin, from any initial law. No section mass has a positive lower bound. -/
theorem reaches (π : Measure ℝ) [IsProbabilityMeasure π] {m : ℕ} (hm : 0 < m) :
    Reaches π (unitDraw.prod (blockLaw unitDraw m)) id score
      (auxiliary m id (fun _ u => u) flip) (m * (1/2) / (m+1)) := by
  refine auxiliary_reaches_order (D := Kernel.const ℝ unitDraw) (Q := sections) hm
    measurable_id measurable_score (fun y => ?_) ⟨1,fun y => ?_⟩ measurable_snd
    (fun _ => ?_) measurable_flip (fun w => (sections_apply w).symm) (fun y v hy hv => ?_)
    (by norm_num) (fun _ => ?_)
  · unfold score
    split <;> simp
  · unfold score
    split <;> simp
  · rw [Kernel.const_apply]
    exact Measure.map_id
  · exact ((score_pos_iff y).mp hy).trans_le (not_lt.mp fun h => hv ((score_pos_iff v).mpr h))
  · rw [Kernel.const_apply]
    exact dominated.ge

end ParticleReview.Shared.Coin
