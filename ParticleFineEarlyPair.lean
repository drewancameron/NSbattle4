module

public import ParticleOccupancyAccumClear
public import ParticleOccupancyScale

/-! # Amplification of two labels before the strict stop

Apply the accumulated-cutoff estimate with twice the extra time R. The
interval ends at log N + R − 2, strictly before the stop. A fixed positive
fraction of R remains beyond the log N units needed for amplification. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {C R u : ℝ} {n : ℕ}

private theorem pair_time (M : Model d) {δ : ℝ} (hδ : 0 < δ)
    (hd : population n * δ ≤ 1) (hl : 2 ≤ log (population n))
    (ω : Noise M.toSamplerData n) :
    occupancyEnd n (2 * occupancyScale n δ) 2 ≤ stopIndex M.toSamplerData n ω δ := by
  have hp : 0 < population n := by unfold population; positivity
  have hr : 0 ≤ log (1 / (population n * δ)) :=
    log_nonneg ((one_le_div (mul_pos hp hδ)).mpr hd)
  have ht : 0 ≤ log (population n) + 2 * occupancyScale n δ / 2 - 2 := by
    linarith only [hl,one_le_occupancyScale n δ]
  have hh : δ < r (log (population n) + 2 * occupancyScale n δ / 2 - 2) := by
    rw [r,← log_lt_iff_lt_exp hδ,occupancyScale,max_eq_right hr,one_div,log_inv,
      log_mul hp.ne' hδ.ne']
    linarith
  simpa only [occupancyEnd,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
    using (completed_lt_index (.gaussian M) hδ ht hh n ω).le

private theorem pair_window (n : ℕ) (D : ℝ) (hC : 0 < C) (hu : 0 < u) (hu' : u < 1)
    (hR : 1 ≤ R) (ht : 4 ≤ u*R) (hl : 2 ≤ log (population n)) :
    let j := completed n ((1+u)/2 * R)
    let k := occupancyEnd n (2*R) 2
    occupancyStart n (2*R) ≤ j ∧ j ≤ k ∧
    population n * exp (-((k:ℝ)-j) / population n + C * (D + (2*R)/(8*(C/(1-u))))) ≤
      exp (3+C*D) * exp (-((1-u)/4 * R)) := by
  intro j k
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hn
  have hr := zero_lt_one.trans_le hR
  have hu1 := sub_pos.mpr hu'
  refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith only [ht] :
    2+(2*R)/4 ≤ (1+u)/2 * R) hp.le),Nat.floor_mono (mul_le_mul_of_nonneg_left
      (by linarith only [hl,mul_nonneg hu1.le hr.le] :
        (1+u)/2 * R ≤ log (population n) + 2*R/2 - 2) hp.le),?_⟩
  have hj : (j:ℝ) ≤ population n * ((1+u)/2*R) := Nat.floor_le (by positivity)
  have hk : population n * (log (population n)+2*R/2-2) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  conv_lhs => lhs; rw [← exp_log hp]
  rw [← exp_add,← exp_add,exp_le_exp,mul_add C,
    show C * (2*R / (8*(C/(1-u)))) = (1-u)/4 * R by field_simp; norm_num,
    ← le_sub_iff_add_le',← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith only [hj,hk,hn]

/-- Two labels at the intermediate time suffice with high probability,
uniformly in the sense that the cut may vary arbitrarily with the row. -/
theorem fine_early_pair (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (a : ℕ → ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      2 ≤ strictCount M (a n) n ω (completed n ((1+u)/2 * occupancyScale n (δ n))) ∧
      a n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := gaussian_reciprocal_bound M
  have hu1 := sub_pos.mpr hu'
  obtain ⟨D,_,hD⟩ := occupancy_accumulated M (div_pos hC hu1)
  have hR := occupancyScale_tendsto hδ hr
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp
    (hR.const_mul_atTop (show 0 < (1-u)/4 by positivity))).const_mul (exp (3+C*D))
  have ht := he.add hD
  rw [mul_zero,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [(hR.const_mul_atTop hu).eventually_ge_atTop 4,hr.eventually_le_const one_pos,
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 2] with n hU hd hl
  let R := occupancyScale n (δ n)
  let j := completed n ((1+u)/2 * R)
  let k := occupancyEnd n (2*R) 2
  let E := {ω | 2 ≤ strictCount M (a n) n ω j}
  let μ := runLaw M.toSamplerData n
  let B := D + (2*R)/(8*(C/(1-u)))
  have hE : MeasurableSet[deletionSigma M.toSamplerData n j] E := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n j
    exact measurableSet_le measurable_const (measurable_strictCount_deletion M (a n) n j)
  have hr1 : 1 ≤ R := one_le_occupancyScale ..
  obtain ⟨hstart,hjk,hfac⟩ := pair_window n D hC hu hu' hr1 hU hl
  have hb := h (D := B) (a := a n) hjk le_rfl hE (fun _ hw => hw)
  rw [show (2:ℝ)-1 = 1 by norm_num,div_one,mul_assoc] at hb
  have hp : 0 < population n := by unfold population; positivity
  have hprob : μ.real E ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hmain := hb.trans ((mul_le_of_le_one_left
    (mul_nonneg hp.le (exp_nonneg _)) hprob).trans hfac)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add hmain le_rfl))
  rintro ω ⟨hw,hq⟩
  by_cases hs : (∑ i ∈ Finset.Ico j k, currentMass M n ω i / population n) ≤ B
  · exact Or.inl ⟨hw,hq.trans (antitone_currentMass M n ω (pair_time M (hδ n) hd hl ω)),hs⟩
  refine Or.inr ⟨2*R,2,by linarith only [hr1],two_pos.le,(lt_of_not_ge hs).trans_le ?_⟩
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Ico_subset_Ico hstart le_rfl
  intro i _ _
  exact div_nonneg (measureReal_nonneg.trans (mass_live_le_currentMass M n ω i 0)) hp.le

end ParticleReview.Shrinking
