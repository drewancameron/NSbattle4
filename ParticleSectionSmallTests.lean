module

public import ParticleSectionLocal
public import ParticleSectionLocalRate

/-! # Negligible record errors for polynomially many small marks

For each requested power p, use excess (p+1) log N. The cells cost
at most 3 log N, and the remaining additive constant is eventually
at most log N. This fixes all coefficients before using the budget limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
open Real (exp log sqrt)
namespace ParticleReview.Growing
open Pool

private theorem cell_log (n : ℕ) :
    log (Fintype.card (SectionCell n)) ≤ 3 * log (population n) := by
  have hn : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : (Fintype.card (SectionCell n) : ℝ) = population n ^ 2 + 1 := by
    simp [SectionCell,population]
  rw [hc]
  refine (Real.log_le_log (by positivity)
    (show population n ^ 2 + 1 ≤ population n ^ 3 by
      nlinarith [mul_nonneg (sq_nonneg (population n)) (sub_nonneg.mpr hn)])).trans_eq ?_
  rw [Real.log_pow]
  norm_num

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

/-- Small deterministic tests have negligible centred records at the root
scale, simultaneously over the family and every completed prefix. -/
theorem SectionRun.small_tests (S : SectionRun π μ ν D Q z F) (hH : 0 ≤ H)
    {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (g : ∀ n, ι n → X → ℝ) (hg : ∀ n i, Measurable (g n i))
    (hb : ∀ n i x, |g n i x| ≤ 1) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hc : ∀ᶠ n in atTop, log (Fintype.card (ι n)) ≤ A * log (population n))
    (hm : ∀ᶠ n in atTop, ∀ i, (∫ x, |g n i x| ∂π) ≤ M * log (population n) / sqrt (population n))
    (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (directLaw π μ n).real
      {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ i,
        ε * sqrt (population n) ≤
          |recordSum z (g n i) (Slice.past z F j ζ) - fluid π z n j (g n i)|})
      atTop (𝓝 0) := by
  obtain ⟨C,_,hl⟩ := S.local_concentration hH
  let P := (p:ℝ) + 1
  let A' := A + 4 + P
  have hP : 0 < P := by unfold P; positivity
  have hA' : 0 ≤ A' := by unfold A'; positivity
  have hN : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsmall := localBudget_small hH C M P A' hM hP.le hA'
  have ht : Tendsto (fun n => 22 / population n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  refine squeeze_zero' (.of_forall fun n => mul_nonneg
    (by unfold population; positivity) measureReal_nonneg) ?_ ht
  filter_upwards [hc,hm,(Real.tendsto_log_atTop.comp hN).eventually (eventually_ge_atTop 1),
      hsmall.eventually_lt_const hε] with n hcard hmass hlog hbudget
  have hn : 0 < population n := by unfold population; positivity
  have h1 : 1 ≤ log (population n) := hlog
  have h2 : 0 < log (population n) := zero_lt_one.trans_le h1
  have ha : log (Fintype.card (ι n)) + log (Fintype.card (SectionCell n)) +
      P * log (population n) + 1 ≤ A' * log (population n) := by
    unfold A'
    linarith only [hcard,cell_log n,h1]
  have hu (i) : (∫ x, |g n i x| ∂π) ≤ (sqrt (M * log (population n) / sqrt (population n)))^2 :=
    (hmass i).trans_eq (Real.sq_sqrt (by positivity)).symm
  have he := hl n (g n) (hg n) (hb n) (Real.sqrt_nonneg _) hu (mul_pos hP h2) ha
  refine (mul_le_mul_of_nonneg_left ((measureReal_mono ?_).trans he)
    (pow_nonneg hn.le p)).trans_eq ?_
  · rintro ζ ⟨j,hj,i,hi⟩
    exact ⟨j,hj,i,((div_lt_iff₀ (Real.sqrt_pos.mpr hn)).mp hbudget).trans_le hi⟩
  rw [sectionBudget_tail,mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hn,
    show (p:ℝ) + -P = -1 by unfold P; ring, Real.rpow_neg_one, div_eq_mul_inv]

end ParticleReview.Growing
