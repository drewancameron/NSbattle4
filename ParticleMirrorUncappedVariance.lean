module

public import ParticleMirrorUncapped
public import ParticleMirrorVariance

/-! # Actual variance limits for uncapped mirror clearance

Compare the index through N² events to the count at fixed cap 2.
Both times are bounded by N and both survivals by one. The eighth
order bound on the probability of missing the fixed cap suffices for
both variance comparisons. The single-attempt hypothesis identifies
the longer count with first passage via mirrorHit_first. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview

private theorem mean_gap_on_miss {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {A : Set Ω} {K : ℝ}
    (ha : MeasurableSet A) (hx : Measurable X) (hy : Measurable Y)
    (bx : ∀ ω, |X ω| ≤ K) (by' : ∀ ω, |Y ω| ≤ K) (he : ∀ ω ∉ A, X ω = Y ω) :
    |(∫ ω, X ω ∂μ) - ∫ ω, Y ω ∂μ| ≤ 2*K*μ.real A := by
  have hi : Integrable X μ := .of_bound hx.aestronglyMeasurable K (ae_of_all _ bx)
  have hj : Integrable Y μ := .of_bound hy.aestronglyMeasurable K (ae_of_all _ by')
  have h : (fun ω => X ω - Y ω) = A.indicator (fun ω => X ω - Y ω) := by
    funext ω
    by_cases hω : ω ∈ A
    · exact (indicator_of_mem hω (fun ω => X ω - Y ω)).symm
    · simp [hω,he ω hω]
  rw [← integral_sub hi hj,h,integral_indicator ha,← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ =>
    (abs_sub _ _).trans ((add_le_add (bx ω) (by' ω)).trans_eq (two_mul K).symm)

private theorem variance_gap_on_miss {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {A : Set Ω} {K : ℝ}
    (ha : MeasurableSet A) (hx : Measurable X) (hy : Measurable Y)
    (bx : ∀ ω, |X ω| ≤ K) (by' : ∀ ω, |Y ω| ≤ K) (he : ∀ ω ∉ A, X ω = Y ω) :
    |variance X μ - variance Y μ| ≤ 6*K^2*μ.real A := by
  have hi : MemLp X 2 μ := .of_bound hx.aestronglyMeasurable K (ae_of_all _ bx)
  have hj : MemLp Y 2 μ := .of_bound hy.aestronglyMeasurable K (ae_of_all _ by')
  have hsq {f : Ω → ℝ} (hf : ∀ ω, |f ω| ≤ K) (ω) : |(f^2) ω| ≤ K^2 := by
    rw [Pi.pow_apply,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf ω) _
  have hs : |(∫ ω, X ω ∂μ) + ∫ ω, Y ω ∂μ| ≤ 2*K := by
    rw [two_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ ?_
    · simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := X) (ae_of_all _ bx))
    · simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := Y) (ae_of_all _ by'))
  rw [variance_eq_sub hi,variance_eq_sub hj,sub_sub_sub_comm,sq_sub_sq,abs_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h₂ := mean_gap_on_miss (μ := μ) ha (hx.pow_const 2) (hy.pow_const 2)
    (hsq bx) (hsq by') (fun ω ho => by simp [he ω ho])
  have h₁ := mean_gap_on_miss (μ := μ) ha hx hy bx by' he
  refine (add_le_add (mul_le_mul hs h₁ (abs_nonneg _) ((abs_nonneg _).trans hs)) h₂).trans_eq ?_
  ring

variable {d : ℕ} (M : Model d) {b : ℝ}

private theorem mirror_cap_transfer (hb : 0 < b) (hB : b ≤ log 2)
    {X Y : ∀ n, Noise M.toSamplerData n → ℝ} {v : ℝ}
    (hx : ∀ n, Measurable (X n)) (hy : ∀ n, Measurable (Y n))
    (bx : ∀ n ω, |X n ω| ≤ population n) (by' : ∀ n ω, |Y n ω| ≤ population n)
    (he : ∀ n ω, (mirrorSchedule M).currentMass n ω (completed n 2) < r b → X n ω = Y n ω)
    (ht : Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n))
      atTop (𝓝 v)) :
    Tendsto (fun n => population n * variance (X n) (runLaw M.toSamplerData n))
      atTop (𝓝 v) := by
  let S := mirrorSchedule M
  have hb' : b < 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨C,hC,h⟩ := hit_failure_bound S (mirrorSchedule_reversible M) hb.le hb' 8 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n => population n * variance (X n) (runLaw M.toSamplerData n) -
      population n * variance (Y n) (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (Tendsto.const_div_atTop hN (6*C))
    intro n
    let N := population n
    have hn : 0 < N := by unfold N population; positivity
    have ha : MeasurableSet {ω | r b ≤ S.currentMass n ω (completed n 2)} :=
      measurableSet_le measurable_const (S.measurable_currentMass n _)
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left (variance_gap_on_miss ha (hx n) (hy n) (bx n)
      (by' n) (fun ω ho => he n ω (lt_of_not_ge ho))) hn.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h n) (by positivity)) hn.le).trans_eq ?_
    change N * (6*N^2 * (C / sqrt N ^ 8)) = 6*C/N
    rw [show sqrt N ^ 8 = N^4 by rw [show 8 = 2*4 by norm_num,pow_mul,sq_sqrt hn.le]]
    field_simp
  simpa only [sub_add_cancel,zero_add] using hg.add ht

/-- By `mirrorHit_first`, the index in this time is almost surely the uncapped first passage. -/
theorem mirrorHitTime_variance (hT : M.T = 1) (hb : 0 < b) (hB : b ≤ log 2) :
    Tendsto (fun n => population n * variance (mirrorHitTime M b n) (runLaw M.toSamplerData n))
      atTop (𝓝 (mirrorTotal b - b)) := by
  rw [← mirrorVariance_eq,← mirror_cutVariance M hT hb.le hB]
  let S := mirrorSchedule M
  have hb' : b ∈ Ico (0:ℝ) 2 := ⟨hb.le,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  have hm (H : ℝ) (n) : Measurable (hitTime S H b n) := (measurable_of_countable
    (f := fun k : ℕ => (k:ℝ) / population n)).comp (measurable_hit S H b n)
  have hN (n) : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine mirror_cap_transfer M hb hB (X := mirrorHitTime M b) (Y := hitTime S 2 b)
    (fun n => hm (population n) n) (hm 2) ?_ ?_ ?_
    (strictHitTime_variance S (mirrorSchedule_reversible M) hb')
  · intro n ω
    have ht := hitTime_mem S (show 0 ≤ population n by linarith [hN n]) b n ω
    exact abs_le.mpr ⟨(show -population n ≤ 0 by linarith [hN n]).trans ht.1,ht.2⟩
  · intro n ω
    have ht := hitTime_mem S (show (0:ℝ) ≤ 2 by norm_num) b n ω
    exact abs_le.mpr ⟨(show -population n ≤ 0 by linarith [hN n]).trans ht.1,ht.2.trans (hN n)⟩
  · intro n ω h
    exact congrArg (fun k : ℕ => (k:ℝ) / population n) (mirrorHit_eq_fixed M b n ω h)

/-- By `mirrorHit_first`, the exponent is almost surely the uncapped first passage. -/
theorem mirrorSurvival_variance (hT : M.T = 1) (hb : 0 < b) (hB : b ≤ log 2) :
    Tendsto (fun n => population n * variance (mirrorSurvival M b n) (runLaw M.toSamplerData n))
      atTop (𝓝 ((r b)^2 * (mirrorTotal b - b))) := by
  rw [← mirrorVariance_eq,← mirror_cutVariance M hT hb.le hB]
  let S := mirrorSchedule M
  have hb' : b ∈ Ico (0:ℝ) 2 := ⟨hb.le,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  have hm (H : ℝ) (n) : Measurable (survival S H b n) := (measurable_of_countable
    (f := fun k : ℕ => (1 - 1/population n)^k)).comp (measurable_hit S H b n)
  have hbound (H : ℝ) (n) (ω) : |survival S H b n ω| ≤ population n := by
    have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 < population n := by linarith
    have ha : 0 ≤ 1 - 1/population n := sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hn))
    unfold survival
    rw [abs_of_nonneg (pow_nonneg ha _)]
    exact (pow_le_one₀ ha (sub_le_self _ (by positivity))).trans hn
  refine mirror_cap_transfer M hb hB (X := mirrorSurvival M b) (Y := survival S 2 b)
    (fun n => hm (population n) n) (hm 2) (fun n => hbound (population n) n) (hbound 2) ?_
    (strictSurvival_variance S (mirrorSchedule_reversible M) hb')
  intro n ω h
  exact congrArg (fun k : ℕ => (1 - 1/population n)^k) (mirrorHit_eq_fixed M b n ω h)

end ParticleReview
