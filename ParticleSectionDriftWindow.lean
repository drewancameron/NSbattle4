module

public import ParticleSectionIndices
public import ParticleSectionDiscount
public import ParticleSectionLiveBound

/-! # Replacing the deterministic horizon in the discounted drift

On a short deterministic window, the absolute sum of all increments
dominates the difference between any two partial sums. A uniform first
moment bound suffices. The chosen index need not be measurable. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

private theorem drift_window_bound {E : Type} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (Y : ℕ → E → ℝ)
    (J : E → ℕ) {H C δ ε : ℝ} (hH : 0 ≤ H) (hC : 0 < C) (hδ : 0 < δ)
    (hd : δ ≤ 1) (hε : 0 < ε) (hN : 1 ≤ population n * δ)
    (hi : ∀ i, Integrable (Y i) P)
    (hb : ∀ i ≤ NestedSampling.completed n (H+1), (∫ ω, |Y i ω| ∂P) ≤ C) :
    P.real {ω | ε ≤ |(∑ i ∈ Finset.range (J ω), Y i ω) / population n -
      (∑ i ∈ Finset.range (NestedSampling.completed n H), Y i ω) / population n|} ≤
      P.real {ω | δ ≤ |(J ω : ℝ) / population n - H|} + 3 * δ * C / ε := by
  let l := NestedSampling.completed n (H-δ)
  let r := NestedSampling.completed n (H+δ)
  let k := NestedSampling.completed n H
  have hn : 0 < population n := by unfold population; positivity
  have hl : l ≤ k := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hr : k ≤ r := Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hr' : r ≤ NestedSampling.completed n (H+1) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hn.le)
  have hw : ((r-l : ℕ) : ℝ) ≤ 3 * population n * δ := by
    rw [Nat.cast_sub (hl.trans hr)]
    have h₁ : (r:ℝ) ≤ population n * (H+δ) := Nat.floor_le (by positivity)
    have h₂ : population n * (H-δ) < (l:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let M (ω : E) := ∑ i ∈ Finset.Ico l r, |Y i ω|
  have hM : Integrable M P := integrable_finsetSum _ fun i _ => (hi i).abs
  have hm : (∫ ω, M ω ∂P) ≤ 3 * population n * δ * C := by
    unfold M
    rw [integral_finsetSum _ (fun i _ => (hi i).abs)]
    refine (Finset.sum_le_sum (fun i h => hb i
      ((Finset.mem_Ico.mp h).2.le.trans hr'))).trans ?_
    rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hw hC.le
  have htail : P.real {ω | ε * population n ≤ M ω} ≤ 3 * δ * C / ε := by
    rw [le_div_iff₀' hε,← mul_le_mul_iff_right₀ hn,← mul_assoc,mul_comm (population n) ε]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hM _).trans
        (hm.trans_eq (by ring))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl htail))
  intro ω h
  by_cases ha : δ ≤ |(J ω : ℝ) / population n - H|
  · exact .inl ha
  obtain ⟨hlo,hhi⟩ := abs_lt.mp (lt_of_not_ge ha)
  have hjl : l ≤ J ω := by
    have hle : population n * (H-δ) ≤ (J ω:ℝ) := (le_div_iff₀' hn).mp (by linarith)
    simpa [l,NestedSampling.completed] using Nat.floor_mono hle
  have hjr : J ω ≤ r := Nat.le_floor ((div_le_iff₀' hn).mp (by linarith))
  let S (j : ℕ) := ∑ i ∈ Finset.range j, Y i ω
  have diff (a b : ℕ) (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r) : |S b - S a| ≤ M ω := by
    unfold S
    rw [← Finset.sum_Ico_eq_sub _ hab]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico hla hbr) (fun _ _ _ => abs_nonneg _))
  change ε ≤ |S (J ω) / population n - S k / population n| at h
  rw [← sub_div,abs_div,abs_of_pos hn,le_div_iff₀ hn] at h
  refine .inr (h.trans ?_)
  rcases le_total k (J ω) with h'|h'
  · exact diff _ _ hl h' hjr
  · rw [abs_sub_comm]
    exact diff _ _ hjl h' hr

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : ℝ} {J : ∀ n, DirectNoise X Ω n → ℕ}

/-- L¹ control of every deterministic summand transfers a drift sum to
a consistent index, with no independence between summands or index. -/
theorem SectionConsistent.drift_window (hJ : SectionConsistent π μ H J) (hH : 0 ≤ H)
    (Y : ∀ n, ℕ → DirectNoise X Ω n → ℝ) (hi : ∀ n i, Integrable (Y n i) (directLaw π μ n))
    {C : ℝ} (hC : 0 < C) (hb : ∀ n i, i ≤ NestedSampling.completed n (H+1) →
      (∫ ζ, |Y n i ζ| ∂directLaw π μ n) ≤ C) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ | ε ≤
      |(∑ i ∈ Finset.range (J n ζ), Y n i ζ) / population n -
        (∑ i ∈ Finset.range (NestedSampling.completed n H), Y n i ζ) / population n|})
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hx => .of_forall fun _ => hx.trans_le measureReal_nonneg,
    fun c hc => ?_⟩
  let δ := min 1 (c * ε / (6 * C))
  have hd : 0 < δ := by unfold δ; positivity
  have ht : Tendsto population atTop atTop := by
    unfold population
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [(hJ δ hd).eventually (gt_mem_nhds (half_pos hc)),
    ht.eventually (eventually_ge_atTop (1/δ))] with n h hN
  have htail : 3 * δ * C / ε ≤ c/2 := by
    rw [div_le_iff₀ hε]
    linarith [(le_div_iff₀ (by positivity : 0 < 6*C)).mp
      (show δ ≤ c*ε/(6*C) from min_le_right _ _)]
  exact (drift_window_bound _ n (Y n) (J n) hH hC hd (min_le_left _ _) hε
    ((div_le_iff₀ hd).mp hN) (hi n) (hb n)).trans_lt
      ((add_lt_add_of_lt_of_le h htail).trans_eq (add_halves c))

namespace SectionRun

variable {W : Type} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X}
    (S : SectionRun π μ ν D Q z F)
include S

/-- A consistent index changes the discounted drift by o(1) in outer probability. -/
theorem discount_window (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (hJ : SectionConsistent π μ H J) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |discountDrift μ z F f (J n ζ) ζ -
        discountDrift μ z F f (NestedSampling.completed n H) ζ|}) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbnd⟩ := S.live_bound (show 0 ≤ H+1 by positivity)
  have hc := hbnd hf hb
  let A (n i : ℕ) (ζ : DirectNoise X Ω n) :=
    directPrediction μ z F f (Slice.past z F i ζ).2 -
      Location.History.liveMean f n i (directHistory z F n ζ)
  let Y (n i : ℕ) (ζ : DirectNoise X Ω n) :=
    remainingWeight n (i+1) * (Real.sqrt (population n) * A n i ζ)
  have hi (n i) : Integrable (Y n i) (directLaw π μ n) :=
    (S.live_integrable hf hb n i).const_mul _
  have hY (n i) (h : i ≤ NestedSampling.completed n (H+1)) :
      (∫ ζ, |Y n i ζ| ∂directLaw π μ n) ≤ C := by
    have hl : remainingWeight n (i+1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (by positivity))
    refine (integral_mono (hi n i).abs (S.live_integrable hf hb n i).abs (fun ζ => ?_)).trans
      (hc n i h)
    change |remainingWeight n (i+1) * (Real.sqrt (population n) * A n i ζ)| ≤ _
    rw [abs_mul,abs_of_pos (show 0 < remainingWeight n (i+1) from Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hl
  have he (n j : ℕ) (ζ : DirectNoise X Ω n) :
      (∑ i ∈ Finset.range j, Y n i ζ) / population n = discountDrift μ z F f j ζ := by
    have hn : 0 < population n := by unfold population; positivity
    change (∑ i ∈ Finset.range j, remainingWeight n (i+1) * (Real.sqrt (population n) * A n i ζ)) /
      population n = (∑ i ∈ Finset.range j, remainingWeight n (i+1) * A n i ζ) / Real.sqrt (population n)
    rw [div_eq_div_iff hn.ne' (Real.sqrt_pos.mpr hn).ne',Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination remainingWeight n (i+1) * A n i ζ * Real.sq_sqrt hn.le
  simpa only [he] using hJ.drift_window hH Y hi hC hY ε hε

end SectionRun
end ParticleReview.Growing
