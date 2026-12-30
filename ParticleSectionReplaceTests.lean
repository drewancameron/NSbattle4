module

public import ParticleSectionReplaceCell
import all ParticleSectionSmallTests

/-! # Small-test comparison with one threshold for all deterministic inputs

The finite local estimate underlying `SectionRun.small_tests` allows the
family to be chosen after the population threshold. Use a logarithmic
confidence parameter and leave marks in distant cells equal to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H M ε : ℝ}

private theorem pop_top : Tendsto population atTop atTop := by
  unfold population
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem SectionRun.small_cells (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (g : SectionCell n → X → ℝ), (∀ i, Measurable (g i)) →
      (∀ i x, |g i x| ≤ 1) →
      (∀ i, (∫ x, |g i x| ∂π) ≤ M * log (population n) / sqrt (population n)) →
      (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ i,
        ε * sqrt (population n) ≤
          |recordSum z (g i) (Slice.past z F j ζ) - fluid π z n j (g i)|} ≤
        22 * exp (-(3 * log (population n))) := by
  obtain ⟨C,_,hl⟩ := S.local_concentration hH
  have hs := localBudget_small hH C M 3 10 hM (by norm_num) (by norm_num)
  filter_upwards [(Real.tendsto_log_atTop.comp pop_top).eventually (eventually_ge_atTop 1),
      hs.eventually_lt_const hε] with n hlog hbudget
  intro g hg hb hm
  have hn : 0 < population n := by unfold population; positivity
  have h1 : 1 ≤ log (population n) := hlog
  have h2 : 0 < log (population n) := zero_lt_one.trans_le h1
  have ha : log (Fintype.card (SectionCell n)) + log (Fintype.card (SectionCell n)) +
      3 * log (population n) + 1 ≤ 10 * log (population n) := by
    linarith only [cell_log n,h1]
  have hu (i) : (∫ x, |g i x| ∂π) ≤ (sqrt (M * log (population n) / sqrt (population n)))^2 :=
    (hm i).trans_eq (Real.sq_sqrt (by positivity)).symm
  refine (measureReal_mono ?_).trans (hl n g hg hb (Real.sqrt_nonneg _) hu (by positivity) ha)
  rintro ζ ⟨j,hj,i,hi⟩
  exact ⟨j,hj,i,((div_lt_iff₀ (Real.sqrt_pos.mpr hn)).mp hbudget).trans_le hi⟩

theorem SectionRun.close_cells (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : ℝ, ∀ u : ℝ → X → ℝ, ReplaceFamily π D Q z u →
      (directLaw π μ n).real {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ i : SectionCell n,
        |leftEdge i - b| ≤ M * log (population n) / sqrt (population n) ∧
        let g := fun x => (u (leftEdge i) x - u b x) / 2
        ε * sqrt (population n) ≤
          |recordSum z g (Slice.past z F j ζ) - fluid π z n j g|} ≤
        22 * exp (-(3 * log (population n))) := by
  filter_upwards [S.small_cells hH (mul_nonneg zero_le_two hM) hε] with n ht
  intro b u hu
  let w := M * log (population n) / sqrt (population n)
  let g (i : SectionCell n) : X → ℝ :=
    if |leftEdge i - b| ≤ w then (fun x => (u (leftEdge i) x - u b x) / 2) else (fun _ => 0)
  have hg (i) : Measurable (g i) := by
    unfold g
    split
    · exact ((hu.measurable _).sub (hu.measurable _)).div_const _
    · exact measurable_const
  have hb (i x) : |g i x| ≤ 1 := by
    unfold g
    split
    · exact abs_half_sub_le (hu.unit _) (hu.unit _) x
    · simp
  have hm (i) : (∫ x, |g i x| ∂π) ≤ 2 * M * log (population n) / sqrt (population n) := by
    have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl := Real.log_nonneg hn
    unfold g
    split
    next h =>
      refine ((hu.cost _ _).trans (mul_le_mul_of_nonneg_left h zero_le_two)).trans_eq ?_
      unfold w
      ring
    simp only [abs_zero, integral_zero]
    positivity
  refine (measureReal_mono ?_).trans (ht g hg hb hm)
  rintro ζ ⟨j,hj,i,hi,he⟩
  refine ⟨j,hj,i,?_⟩
  rw [show g i = (fun x => (u (leftEdge i) x - u b x) / 2) from ite_eq_left hi]
  exact he

theorem close_cell_width {n j : ℕ} {A C a b : ℝ} {i : SectionCell n}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hl : 1 ≤ log (population n))
    (ha : a ∈ Icc (leftEdge i) (rightEdge i))
    (hr : |a - radius n j| * population n ≤
      3 * (A * (1 + 3 * log (population n)) * sqrt (population n)) + 1)
    (hb : |b - radius n j| ≤ C / population n) :
    |leftEdge i - b| ≤ (2 + 12*A + C) * log (population n) / sqrt (population n) := by
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : 0 < population n := zero_lt_one.trans_le hn
  have hs : 1 ≤ sqrt (population n) := Real.one_le_sqrt.mpr hn
  have hq : |leftEdge i - a| * population n ≤ 1 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha.1)]
    refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr ha.2) hp.le).trans ?_
    field_simp
    exact hn
  have he : |leftEdge i - b| * population n ≤
      (2 + 12*A + C) * log (population n) * sqrt (population n) := by
    refine (mul_le_mul_of_nonneg_right ((abs_sub_le _ a _).trans
      (add_le_add le_rfl (abs_sub_le _ (radius n j) _))) hp.le).trans ?_
    rw [add_mul,add_mul,abs_sub_comm (radius n j)]
    have ht := one_le_mul_of_one_le_of_one_le hl hs
    have hc := le_mul_of_one_le_right hC ht
    have hu := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hl) (Real.sqrt_nonneg (population n))
    linarith only [hq,hr,(le_div_iff₀ hp).mp hb,ht,hc,hu]
  refine ((le_div_iff₀ hp).mpr he).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]

end ParticleReview.Growing
