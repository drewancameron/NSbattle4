module

public import ParticleShrinkingRatio
public import ParticleShrinkingCentre

/-! # The stopping clock and evidence at arbitrarily small positive tolerances

The exceptional set covers all sufficiently small tolerances simultaneously.
The clock is centred additively in event time. No fluctuation rate at a
moving level is asserted. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε : ℝ}

theorem time_eq_log_ratio (n k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (k : ℝ) / population n + Real.log δ = -Real.log (remainingWeight n k / δ) := by
  rw [Real.log_div (show 0 < remainingWeight n k from Real.exp_pos _).ne' hδ.ne',
    remainingWeight, Real.log_exp, population]
  ring

/-- A single outer probability controls all three errors over a continuum of
tolerances. The cutoff η depends on the desired fixed accuracy. -/
theorem uniform_bound (hrev : S.Reversible) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
        let k := S.stopIndex n ω δ
        (ε ≤ |remainingWeight n k / δ - M.evidence| ∨
         ε ≤ |(k : ℝ) / population n + Real.log δ + Real.log M.evidence| ∨
         ε ≤ |S.total n ω k - M.evidence|)} ≤ C / Real.sqrt (population n)^p := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  obtain ⟨b,hb,hlog⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_log hz.ne') ε hε
  obtain ⟨η,hη,hh⟩ := ratio_uniform_bound S hrev (lt_min hε hb)
  refine ⟨η,hη,fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := hh p hp
  obtain ⟨D,hD,hd⟩ := gridTotal_uniform_bound S hrev
    M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded hε p hp
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hc] with n hn
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hn (hd n)))
  rintro ω ⟨δ,hδ,hsmall,ha|ha|ha⟩
  · exact Or.inl ⟨δ,hδ,hsmall,(min_le_left _ _).trans ha⟩
  · left
    refine ⟨δ,hδ,hsmall,le_of_not_gt fun hx => ?_⟩
    have hl := hlog (show dist (remainingWeight n (S.stopIndex n ω δ) / δ) M.evidence < b by
      rw [Real.dist_eq]; exact (lt_min_iff.mp hx).2)
    rw [Real.dist_eq, ← abs_neg, neg_sub, sub_eq_add_neg, add_comm] at hl
    rw [time_eq_log_ratio _ _ hδ] at ha
    exact ha.not_gt hl
  · exact Or.inr ⟨S.stopIndex n ω δ,ha⟩

variable {δ t : ℕ → ℝ}

/-- The same bound relative to the deterministic positive crossing at each
row tolerance. There is no condition on the speed of decrease of δ. -/
theorem crossing_bound (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ht : ∀ n, 0 < t n)
    (hc : ∀ n, (PositivePayoff.likelihood M).gapCentre M (δ n) (t n) = 0)
    (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω |
        let k := S.stopIndex n ω (δ n)
        (ε ≤ |(k : ℝ) / population n - t n| ∨
         ε ≤ |remainingWeight n k / δ n - M.evidence| ∨
         ε ≤ |S.total n ω k - M.evidence|)} ≤ C / Real.sqrt (population n)^p := by
  obtain ⟨η,hη,h⟩ := uniform_bound S hrev (half_pos hε)
  obtain ⟨C,hC,hh⟩ := h p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,hd.eventually_lt_const hη,
    Metric.tendsto_nhds.mp (centre_log M hδ hd ht hc) _ (half_pos hε)] with n hn hs he
  rw [Real.dist_eq, sub_neg_eq_add] at he
  refine le_trans (measureReal_mono ?_) hn
  intro ω ha
  refine ⟨δ n,hδ n,hs,?_⟩
  rcases ha with ha|ha|ha
  · right; left
    apply le_of_not_gt
    intro hx
    exact ha.not_gt (abs_lt.mpr ⟨by linarith [(abs_lt.mp hx).1,(abs_lt.mp he).2],
      by linarith [(abs_lt.mp hx).2,(abs_lt.mp he).1]⟩)
  · exact Or.inl ((half_le_self hε.le).trans ha)
  · exact Or.inr (Or.inr ((half_le_self hε.le).trans ha))

theorem crossing_lln (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ht : ∀ n, 0 < t n)
    (hc : ∀ n, (PositivePayoff.likelihood M).gapCentre M (δ n) (t n) = 0)
    (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      let k := S.stopIndex n ω (δ n)
      (ε ≤ |(k : ℝ) / population n - t n| ∨
       ε ≤ |remainingWeight n k / δ n - M.evidence| ∨
       ε ≤ |S.total n ω k - M.evidence|)}) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := crossing_bound S hrev hδ hd ht hc hε 1 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simp only [pow_one] at h
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) h
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)

end ParticleReview.Shrinking
