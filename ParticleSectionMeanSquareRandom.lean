module

public import ParticleSectionMeanSquareWindow
public import ParticleSectionMeanSquareRare
public import ParticleSectionMeanSquareLive
public import ParticleSectionMeanSquareIndex

/-! # Mean square comparison of a random endpoint and a fixed horizon

Work on the same labelled row. A short deterministic window controls
the two sums. Outside that window the total itself remains bounded,
so the exceptional probability only needs to be o(1/N). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
open Real (sqrt)
namespace ParticleReview.Growing
open Pool Location

private theorem window_width {U : Type} [MeasurableSpace U] (P : Measure U)
    [IsProbabilityMeasure P] {M : U → ℝ} {B δ : ℝ} {n : ℕ}
    (hi : MemLp M 2 P) (hb : (∫ ω, (M ω)^2 ∂P) ≤ B * δ)
    (hN : 1 ≤ population n * δ) :
    let A (ω) := M ω + 4 / sqrt (population n)
    MemLp A 2 P ∧ (∫ ω, (A ω)^2 ∂P) ≤ (2 * B + 32) * δ := by
  intro A
  have hn : 0 < population n := by unfold population; positivity
  have ha : MemLp A 2 P := hi.add (memLp_const _)
  refine ⟨ha, (integral_mono ha.integrable_sq
    ((hi.integrable_sq.const_mul 2).add (integrable_const (32 / population n))) ?_).trans ?_⟩
  · intro ω
    have h : (4 / sqrt (population n))^2 = 16 / population n := by
      rw [div_pow,Real.sq_sqrt hn.le]
      norm_num
    simp only [A,Pi.add_apply]
    rw [show 32 / population n = 2 * (4 / sqrt (population n))^2 by rw [h]; ring]
    linarith only [sq_nonneg (M ω - 4 / sqrt (population n))]
  · simp only [Pi.add_apply]
    rw [integral_add (hi.integrable_sq.const_mul 2) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hb zero_le_two)
      ((div_le_iff₀ hn).mpr (by linarith only [hN]))

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

private def weighted_drift (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (n i : ℕ) (ζ : DirectNoise X Ω n) :=
  remainingWeight n (i+1) * (sqrt (population n) *
    (directPrediction μ z F f (Slice.past z F i ζ).2 -
      History.liveMean f n i (directHistory z F n ζ)))

omit [MeasurableSpace X] [IsProbabilityMeasure μ] in
private theorem weighted_drift_sum (μ : Measure Ω) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) {n : ℕ} (ζ : DirectNoise X Ω n) (j : ℕ) :
    (∑ i ∈ Finset.range j, weighted_drift μ z F f n i ζ) / population n =
      discountDrift μ z F f j ζ := by
  have hn : 0 < population n := by unfold population; positivity
  let d (i : ℕ) := directPrediction μ z F f (Slice.past z F i ζ).2 -
    History.liveMean f n i (directHistory z F n ζ)
  change (∑ i ∈ Finset.range j, remainingWeight n (i+1) * (sqrt (population n) * d i)) /
    population n = (∑ i ∈ Finset.range j, remainingWeight n (i+1) * d i) / sqrt (population n)
  rw [div_eq_div_iff hn.ne' (Real.sqrt_pos.mpr hn).ne',Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination remainingWeight n (i+1) * d i * Real.sq_sqrt hn.le

omit [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
private theorem window_total_gap (π : Measure X) (μ : Measure Ω)
    (z : X → ℝ) (F : ℝ → X → Ω → X) (hb : ∀ x, |f x| ≤ 1)
    {n : ℕ} (ζ : DirectNoise X Ω n) (j k : ℕ) :
    let I (i) := sectionInnovation μ z F (discounted f n i) i ζ
    let A (i) := weighted_drift μ z F f n i ζ
    |sectionReport π z F f j ζ - sectionReport π z F f k ζ| ≤
      |((∑ i ∈ Finset.range j, I i) - (∑ i ∈ Finset.range k, I i)) / sqrt (population n)| +
      |((∑ i ∈ Finset.range j, A i) - (∑ i ∈ Finset.range k, A i)) / population n| +
      4 / sqrt (population n) := by
  intro I A
  let T (l) := sectionReport π z F f l ζ
  let L (l) := sectionProjection π μ z F f (discounted f) l ζ + discountDrift μ z F f l ζ
  have hc (l) : |T l - L l| ≤ 2 / sqrt (population n) := total_discount π μ z F f l ζ hb
  have h : |T j - T k| ≤ |L j - L k| + 4 / sqrt (population n) := by
    refine (abs_sub_le _ (L j) _).trans ((add_le_add (hc j)
      ((abs_sub_le _ (L k) _).trans (add_le_add le_rfl ((abs_sub_comm _ _).trans_le (hc k))))).trans_eq ?_)
    ring
  refine h.trans (add_le_add ?_ le_rfl)
  unfold L A
  rw [add_sub_add_comm, sectionProjection, sectionProjection, add_sub_add_left_eq_sub,
    ← sub_div, sub_div (∑ i ∈ Finset.range j, weighted_drift μ z F f n i ζ),
    weighted_drift_sum, weighted_drift_sum]
  exact abs_add_le ..

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

private theorem window_unit_L2 (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionFast π μ H J) :
    Tendsto (fun n => ∫ ζ, (sectionReport π z F f (J n ζ) ζ -
      sectionReport π z F f (NestedSampling.completed n H) ζ)^2 ∂directLaw π μ n)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbnd⟩ := S.live_second (show 0 ≤ H+1 by positivity)
  let Y (n : ℕ) (ζ : DirectNoise X Ω n) := sectionReport π z F f (J n ζ) ζ -
    sectionReport π z F f (NestedSampling.completed n H) ζ
  refine square_rare (P := directLaw π μ) (Y := Y) (C := 2) (A := 2 * (384 + 18 * C) + 32)
    (fun n => ?_) (fun n ζ => ?_) (fun δ hδ hd => ?_)
  · exact (((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _).sub
      (((measurable_row_total S.rank S.draw hf
        (J := fun _ => NestedSampling.completed n H) measurable_const).sub_const _).const_mul _)
  · unfold Y sectionReport
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      ((add_le_add (Slice.total_bound hb z _ _) (Slice.total_bound hb z _ _)).trans_eq (by norm_num)))
      (Real.sqrt_nonneg _)
  refine ⟨fun n => {ζ | δ ≤ |(J n ζ:ℝ) / population n - H|},
    fun n => measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (hm n)).div_const _).sub_const _)), hJ δ hδ, ?_⟩
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/δ))] with n h
  have hN := (div_le_iff₀ hδ).mp h
  have hi (j : ℕ) (hj : j ≤ NestedSampling.completed n (H+1)) :
      MemLp (weighted_drift μ z F f n j) 2 (directLaw π μ n) ∧
      (∫ ζ, (weighted_drift μ z F f n j ζ)^2 ∂directLaw π μ n) ≤ C := by
    obtain ⟨h₁,h₂⟩ := hbnd hf hb n j hj
    have hw : remainingWeight n (j+1) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
    have hw' : 0 < remainingWeight n (j+1) := Real.exp_pos _
    have hi := h₁.const_mul (remainingWeight n (j+1))
    refine ⟨hi,(integral_mono hi.integrable_sq h₁.integrable_sq (fun ζ => ?_)).trans h₂⟩
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hw'.le hw)
  obtain ⟨M,hM,h₂,hmax⟩ := section_square_window (directLaw π μ n) (sectionFiltration X Ω n)
    (fun i => sectionInnovation μ z F (discounted f n i) i)
    (fun i => measurable_sectionInnovation μ S.rank S.draw (hf.const_mul _) n i)
    (fun i ζ => by simpa using abs_sectionInnovation_le μ z F (abs_discounted hb n i) i ζ)
    (fun i => condExp_sectionInnovation π μ S.rank S.draw (hf.const_mul _)
      (abs_discounted hb n i) n i)
    (weighted_drift μ z F f n) n hH hC hδ hd hN hi
  obtain ⟨hi',hb'⟩ := window_width (directLaw π μ n) hM h₂ hN
  refine ⟨_, hi', hb', fun ζ hζ => ?_⟩
  exact (window_total_gap π μ z F hb ζ (J n ζ) (NestedSampling.completed n H)).trans
    (add_le_add (hmax ζ _ (lt_of_not_ge hζ)) le_rfl)

/-- A measurable index with o(1/N) error probability at every fixed
accuracy preserves the centred completed total in mean square. -/
theorem window_L2 (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionFast π μ H J) :
    Tendsto (fun n => ∫ ζ, (sectionReport π z F f (J n ζ) ζ -
      sectionReport π z F f (NestedSampling.completed n H) ζ)^2 ∂directLaw π μ n)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  let c := max 1 C
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let g (x) := f x / c
  have hg (x) : |g x| ≤ 1 := by
    rw [show g x = _ / c from rfl,abs_div,abs_of_pos hc]
    exact div_le_one_of_le₀ ((hC x).trans (le_max_right _ _)) hc.le
  have he := S.window_unit_L2 hH (hf.div_const c) hg hm hJ
  have hf' : (fun x => c * g x) = f := funext fun x => mul_div_cancel₀ _ hc.ne'
  rw [← hf']
  simp_rw [sectionReport_const_mul,← mul_sub,mul_pow,integral_const_mul]
  simpa only [mul_zero] using he.const_mul (c^2)

end SectionRun
end ParticleReview.Growing
