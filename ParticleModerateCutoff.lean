module

public import ParticleModeratePeak
public import ParticleShrinkingGaussian
import all ParticleLateStopControl
import RefreshGaussianRows

/-! # Relative accuracy of the physical cutoff above the population mesh

The maximum of the actual cloud is compared with the assigned mass by
two deterministic indicators. The upper bound uses the next completed
total, which is available on the original infinite stream.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

theorem thin_rank_total (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k,
      ε * δ n ≤ |gridTotal (.gaussian M) (rankMark M (c*δ n)) n ω k - c*δ n|})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨B,b,hB,hb,hs⟩ := gaussian_small_cut_endpoint M _ (half_pos hη)
  have ht : Tendsto (fun n => c*δ n) atTop (𝓝 0) := by simpa using hd.const_mul c
  have hg := tendsto_sqrt_atTop.comp hbig
  filter_upwards [hs,ht.eventually_lt_const hb,ht.eventually_lt_const one_pos,
    hg.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (B*(sqrt c+1)/ε))] with n hn ha ha' hu hv
  have hN : 0 < population n := by unfold population; positivity
  have hr := hδ n
  have hp := mul_pos hc hr
  have hx := hn _ ⟨hp,ha.le⟩ (rankMark_measurable M (c*δ n)) (rankMark_bound M (c*δ n))
    (fun x h => by simp [rankMark,cutTest,h])
  rw [integral_rankMark M ⟨hp.le,ha'.le⟩] at hx
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans hx) (half_lt_self hη)
  rintro ω ⟨k,hk⟩
  refine ⟨k,le_trans ?_ (mul_le_mul_of_nonneg_left hk (sqrt_nonneg _))⟩
  simp only [Function.comp_apply,sqrt_mul hN.le] at hu hv
  have h1 : 1 / sqrt (population n) ≤ sqrt (δ n) := (div_le_iff₀' (sqrt_pos.mpr hN)).mpr hu
  rw [sqrt_mul hc.le]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hB.le).trans ?_
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hv) (sqrt_nonneg (δ n))
  nlinarith only [h2,congrArg (fun y => sqrt (population n)*ε*y) (sq_sqrt hr.le)]

private theorem assigned_mass (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) / δ n - M.evidence|})
      atTop (𝓝 0) := by
  obtain ⟨t,_,_,_,hw⟩ := gaussian_stopping M hδ hd
  obtain ⟨C,_,hc⟩ := hw _ he 1 one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_sqrt_atTop.comp hN).const_div_atTop C) (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hc] with n hn
  rw [pow_one] at hn
  exact (measureReal_mono (fun _ h => Or.inr (Or.inl h))).trans hn

theorem gaussian_stop_cutoff_relative (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) / δ n - M.evidence|})
      atTop (𝓝 0) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let a := min (ε/3) (M.evidence/3)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have h1 : 3*a ≤ ε := by unfold a; linarith [min_le_left (ε/3) (M.evidence/3)]
  have h2 : 3*a ≤ M.evidence := by unfold a; linarith [min_le_right (ε/3) (M.evidence/3)]
  have hl := thin_rank_total M hδ hd hbig (show 0 < M.evidence-2*a by linarith) ha
  have hu := thin_rank_total M hδ hd hbig (show 0 < M.evidence+2*a by positivity) ha
  have ht := (assigned_mass M hδ hd ha).add (hl.add hu)
  rw [zero_add,zero_add] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) ht
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl (measureReal_union_le ..)))
  intro ω hω
  let k := stopIndex M.toSamplerData n ω (δ n)
  let q := currentMass M n ω k
  change ε ≤ |q/δ n-M.evidence| at hω
  by_cases h : a ≤ |remainingWeight n k / δ n - M.evidence|
  · exact Or.inl h
  have hp := hδ n
  have hv := abs_lt.mp (lt_of_not_ge h)
  have hvl := (lt_div_iff₀ hp).mp (show M.evidence-a < remainingWeight n k/δ n by linarith)
  have hvu := (div_lt_iff₀ hp).mp (show remainingWeight n k/δ n < M.evidence+a by linarith)
  have hs : (RefreshSchedule.gaussian M).currentMass n ω k = q :=
    RefreshSchedule.gaussian_currentMass M n ω k
  right
  rcases le_abs.mp hω with hq|hq
  · right
    refine ⟨k+1,?_⟩
    have hq' : (M.evidence+2*a)*δ n ≤ (RefreshSchedule.gaussian M).currentMass n ω k := by
      rw [hs]
      exact (le_div_iff₀ hp).mp (by linarith)
    have hg := rankMark_before (.gaussian M) hq' (Nat.lt_succ_self k)
    have hw : remainingWeight n (k+1) ≤ remainingWeight n k := by
      apply exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      push_cast
      linarith
    apply le_trans _ (neg_le_abs _)
    linarith only [hg,hw,hvu]
  · left
    refine ⟨k,?_⟩
    have hq' : (RefreshSchedule.gaussian M).currentMass n ω k < (M.evidence-2*a)*δ n := by
      rw [hs]
      exact (div_lt_iff₀ hp).mp (by linarith)
    have hg := rankMark_after (.gaussian M) hq' le_rfl
    apply le_trans _ (le_abs_self _)
    linarith only [hg,hvl]

end ParticleReview.Shrinking
