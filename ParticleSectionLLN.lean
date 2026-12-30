module

public import ParticleSectionPath
public import ParticleSectionReports
public import ParticleSectionStop

/-! # Fixed-tolerance laws of large numbers for shared sections

Fixed errors are smaller in probability than every inverse population
power. The uniform estimates concern completed event indices, with the
initial cloud at zero. The search itself starts at index one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location Menu

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L : X → ℝ} {F : ℝ → X → Ω → X} {H A ε δ a : ℝ}

private theorem pop_div (c : ℝ) :
    Tendsto (fun n => c / population n) atTop (𝓝 0) := by
  have h : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop h

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- Transfer a deterministic implication on the good paths. Pick the
confidence exponent after the requested power, before the population. -/
theorem small (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (hH : 0 ≤ H)
    {E : ∀ n, Set (History X n)}
    (he : ∀ A : ℝ, 0 ≤ A → ∀ᶠ n in atTop, ∀ ζ, PathGood π z F f n H A ζ →
      directHistory z F n ζ ∉ E n) : Slice.Small π μ z F E := by
  intro p
  let A := (p:ℝ) + 2
  let C := (2 * H + 3) * (2 + 4 * (H+1)^2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine squeeze_zero' (.of_forall fun n => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) ?_ (pop_div C)
  filter_upwards [he A hA] with n hn
  have hp : 0 < population n := by unfold population; positivity
  have hi : directHistory z F n ⁻¹' E n ⊆ {ζ | ¬ PathGood π z F f n H A ζ} :=
    fun ζ hζ h => hn ζ h hζ
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono hi).trans (S.path hf hb hH hA n))
    (pow_nonneg hp.le p)).trans_eq ?_
  change population n ^ p * (C * population n ^ (1-A)) = _
  rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hp,
    show (p:ℝ) + (1-A) = -1 by unfold A; ring,Real.rpow_neg_one,div_eq_mul_inv]

/-- Joint control of completed totals and the unnormalised live contribution. -/
theorem uniform_reports (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hH : 0 ≤ H) (hε : 0 < ε) :
    Slice.Small π μ z F (fun n => {P | ∃ j ≤ NestedSampling.completed n H,
      ε ≤ |History.total z f n j P - ∫ x, f x ∂π| ∨
      ε ≤ |remainingWeight n j * History.liveMean f n j P -
        ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x ∂π|}) := by
  obtain ⟨B,hb⟩ := bf
  let c := |B| + 1
  have hc : 0 < c := by unfold c; positivity
  let g (x : X) := f x / c
  have hg : Measurable g := hf.div_const c
  have bg (x) : |g x| ≤ 1 := by
    unfold g; rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    exact (hb x).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  refine S.small hg bg hH (fun A _ => ?_)
  have hr := recordRadius_small hH A
  have ht := ((hr.add ((hr.const_mul 2).add (pop_div 1))).const_mul 2)
  have hw := (hr.const_mul 2).add (pop_div (2*H))
  simp only [mul_zero,add_zero] at ht hw
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos hε hc)),
    hw.eventually (gt_mem_nhds (div_pos hε hc))] with n hn hn'
  intro ζ hζ hbad
  obtain ⟨j,hj,he⟩ := hbad
  let P := directHistory z F n ζ
  have heq : History.liveMean g n j P = History.liveMean f n j P / c := by
    simp only [History.liveMean,g,← Finset.sum_div]
    ring
  rcases he with he|he
  · have hu := hζ.total S.rank S.uniform bg hj
    have he' : History.total z g n j P = History.total z f n j P / c := by
      simp only [History.total,heq,History.deadSum,g,← mul_div_assoc,← Finset.sum_div,add_div]
    change |History.total z g n j P - ∫ x, f x / c ∂π| ≤ _ at hu
    rw [he',integral_div,← sub_div,abs_div,abs_of_pos hc,mul_div_assoc] at hu
    exact (not_lt_of_ge (div_le_div_of_nonneg_right he hc.le)) (hu.trans_lt
      (by simpa only [add_assoc] using hn))
  · have hu := hζ.weighted S.rank S.uniform hg bg hH hj
    change |remainingWeight n j * History.liveMean g n j P -
      ∫ x in {x | z x < Real.exp (-(j:ℝ) / population n)}, f x / c ∂π| ≤ _ at hu
    rw [heq,integral_div,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hc,add_div,mul_div_assoc] at hu
    exact (not_lt_of_ge (div_le_div_of_nonneg_right he hc.le)) (hu.trans_lt hn')

theorem totals : SectionTotals π μ z F := by
  intro u hu bu H ε hH hε p
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono (Set.preimage_mono ?_) (measure_ne_top _ _))
      (by unfold population; positivity)) (S.uniform_reports hu bu hH hε p)
  rintro P ⟨j,hj,h⟩
  exact ⟨j,hj,.inl h⟩

theorem gap (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hδ : 0 < δ) (hH : 0 ≤ H) (hε : 0 < ε) :
    Slice.Small π μ z F (fun n => {P | ∃ j ≤ NestedSampling.completed n H, ε ≤
      |History.gap z L δ n j P - gapCentre π z L δ (j / population n)|}) := by
  let η := ε / (1 + 2 * δ)
  have hη : 0 < η := by unfold η; positivity
  intro p
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono (Set.preimage_mono ?_) (measure_ne_top _ _))
      (by unfold population; positivity)) (S.uniform_reports hL bL hH hη p)
  rintro P ⟨j,hj,h⟩
  refine ⟨j,hj,?_⟩
  by_contra! hbad
  have he : (1+2*δ)*η = ε := mul_div_cancel₀ _ (by positivity)
  have ht := (abs_lt.mp hbad.1)
  have hw := (abs_lt.mp hbad.2)
  rw [gapCentre,cutMean,r,mul_div_cancel₀ _ (Real.exp_pos _).ne',← neg_div,
    History.gap] at h
  unfold History.total at ht
  apply (not_lt_of_ge h)
  rw [abs_lt]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left ht.1 hδ,mul_lt_mul_of_pos_left ht.2 hδ,
    mul_lt_mul_of_pos_left hw.1 hδ,mul_lt_mul_of_pos_left hw.2 hδ]

end SectionRun
end ParticleReview.Growing
