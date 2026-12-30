module

public import ParticleMixDeadline

/-! # Absolute moments at both strict searches for any controlled selector

The lifted uncapped total already has moments of every integer order.
On a deadline miss, the original total is bounded and a polynomial
population factor is absorbed by the miss probability. No oracle
comparison is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Menu.Lift.Stopped

private theorem force_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hs : MeasurableSet S)
    {X Y : Ω → ℝ} (hy : Measurable Y) (he : ∀ ω ∉ S, Y ω = X ω)
    {U c K : ℝ} (hb : ∀ᵐ ω ∂P, |Y ω| ≤ U) (n p : ℕ)
    (hi : Integrable (fun ω => |Real.sqrt (population n) * (X ω - c)| ^ p) P)
    (hk : (∫ ω, |Real.sqrt (population n) * (X ω - c)| ^ p ∂P) ≤ K) :
    Integrable (fun ω => |Real.sqrt (population n) * (Y ω - c)| ^ p) P ∧
    (∫ ω, |Real.sqrt (population n) * (Y ω - c)| ^ p ∂P) ≤
      K + (population n ^ p * P.real S) * (|U| + |c|)^p := by
  let A := (population n * (|U| + |c|))^p
  let F (ω : Ω) := |Real.sqrt (population n) * (Y ω - c)| ^ p
  let G (ω : Ω) := |Real.sqrt (population n) * (X ω - c)| ^ p
  have hm : Measurable F :=
    (continuous_abs.measurable.comp ((hy.sub_const c).const_mul _)).pow_const p
  have ha : ∀ᵐ ω ∂P, F ω ≤ A := by
    filter_upwards [hb] with ω hω
    have hn : 1 ≤ population n := by unfold population; linarith
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_self_iff.mpr (.inr hn))
      ((abs_sub ..).trans (add_le_add (hω.trans (le_abs_self _)) le_rfl))
      (abs_nonneg _) (zero_le_one.trans hn)
  have hF : Integrable F P := by
    refine .of_bound hm.aestronglyMeasurable A ?_
    filter_upwards [ha] with ω hω
    rwa [Real.norm_of_nonneg (show 0 ≤ F ω by unfold F; positivity)]
  have hG : Integrable G P := hi
  have hS : Integrable (S.indicator (fun _ => A)) P := (integrable_const _).indicator hs
  refine ⟨hF,(integral_mono_ae hF (hG.add hS) ?_).trans ?_⟩
  · filter_upwards [ha] with ω hω
    rw [Pi.add_apply]
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      exact hω.trans (le_add_of_nonneg_left (by unfold G; positivity))
    rw [indicator_of_notMem hw,add_zero]
    unfold F G
    rw [he ω hw]
  rw [integral_add' hG hS,integral_indicator_const _ hs,smul_eq_mul]
  exact add_le_add hk (le_of_eq (by unfold A; rw [mul_pow]; ring))

variable {d : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B U : ℝ}

/-- Each search gives a uniform bound over rows for every fixed bounded
mark and positive integer order, even for a selector outside the tracking class. -/
theorem scaled_totals (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (C : Selector E ι)
    (hu : Measurable u) (bu : ∀ y, |u y| ≤ U) (p : ℕ) (hp : 0 < p) :
    let R := fun J : ∀ n, TargetNoise M E n → ℕ => ∃ K : ℝ, ∀ n,
      Integrable (fun ζ => |Real.sqrt (population n) *
        (D.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π)| ^ p) (targetLaw M π n) ∧
      (∫ ζ, |Real.sqrt (population n) *
        (D.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π)| ^ p ∂targetLaw M π n) ≤ K
    R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
      R (fun n => D.deadlineIndex C L δ (H n) n) := by
  intro R
  have hz : Measurable z := D.rank_eq (i 0) ▸ (D.presentation (i 0)).measurable_rank
  have hx : R (D.targetIndex C L δ) := by
    obtain ⟨A,ha⟩ := (D.rule C).menuZeroScaled_abs_moments (D.rule_recordCut_moments C)
      (hL.comp D.measurable_encode) (fun x => h0 _) (fun x => hb _) hδ h.positive
      (by rw [D.gap_eq hz hL,h.crossing])
      (fun s hs hst => by rw [D.gap_eq hz hL]; exact h.before s hs hst)
      (fun s hts => by rw [D.gap_eq hz hL]; exact h.after s hts)
      (hu.comp D.measurable_encode) (fun x => bu _) p hp
    refine ⟨A,fun n => ?_⟩
    let X (ζ : TargetNoise M E n) := D.targetTotal C n ζ (D.targetIndex C L δ n ζ) u
    have hm : Measurable X := D.measurable_targetTotal_targetIndex C hL hu δ n
    have hid : IdentDistrib
        (fun ω => |(D.rule C).zeroScaled (L ∘ D.encode) δ (u ∘ D.encode) n ω| ^ p)
        (fun ζ => |Real.sqrt (population n) * (X ζ - ∫ y, u y ∂π)| ^ p)
        (runLaw M.toSamplerData n) (targetLaw M π n) := by
      refine D.transfer_identDistrib C
        ((continuous_abs.measurable.comp ((hm.sub_const _).const_mul _)).pow_const p) ?_
      intro ω hω
      unfold X AdaptiveRule.zeroScaled AdaptiveRule.zeroObserved
      rw [hω.stoppedTotal,D.integral_comp hu]
    exact ⟨hid.integrable_snd (ha n).1,hid.integral_eq.symm.trans_le (ha n).2⟩
  refine ⟨hx,fun H hH => ?_⟩
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B',hB'⟩ := (h.miss_rate hL h0 hb hδ C hH p).bddAbove_range
  refine ⟨A + B' * (|U| + |∫ y, u y ∂π|)^p,fun n => ?_⟩
  let J := D.deadlineIndex C L δ (H n) n
  let Y (ζ : TargetNoise M E n) := D.targetTotal C n ζ (J ζ) u
  have hm : Measurable Y :=
    D.measurable_targetTotal_index C hu (D.measurable_deadlineIndex C hL δ (H n) n)
  have hy : ∀ᵐ ζ ∂targetLaw M π n, |Y ζ| ≤ U := by
    have hi := D.measurePreserving_inputs n
    rw [← hi.map_eq]
    apply (ae_map_iff hi.measurable.aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp hm) measurable_const)).mpr
    filter_upwards [D.agreement_ae C n] with ω hω
    change |Y (D.inputs n ω)| ≤ U
    unfold Y
    rw [hω.total]
    exact (D.rule C).abs_markedTotal_le n ω _ (fun _ => bu _)
  obtain ⟨hi,hl⟩ := force_power (D.measurableSet_deadlineMiss C hL δ (H n) n) hm
    (fun ζ hζ => congrArg (fun k => D.targetTotal C n ζ k u) (D.deadlineIndex_of_hit C hζ))
    hy n p (hA n).1 (hA n).2
  exact ⟨hi,hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hB' ⟨n,rfl⟩)
    (by positivity)))⟩

end ParticleReview.Menu.Lift.Stopped
