module

public import ParticleConullShrinkingLive
public import ParticleConullShrinkingTotal
public import ParticleConullShrinkingIndex
public import ParticleShrinkingLaw

/-! # Small tolerances on an almost surely ordered target

A conull relation between live means and cumulative dead scores suffices.
At late times one strict clearance controls every subsequent live mean.
The proof keeps the exceptional set independent of the tolerance. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Conull.Payoff
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] [MeasurableEq E] {P : Presentation S E} (g : Payoff P) {ε : ℝ}

theorem shrinking_bound (hrev : S.Reversible) (hb : ∀ y, g.value y ≤ 1)
    (hpeak : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ y ∂P.prior, P.rank y < r B → 1 - ε < g.value y)
    (hdead : ∀ n, ∀ᵐ ζ ∂P.targetLaw n, ∀ k, g.dead n ζ k ≤
      (1 - remainingWeight n k) * P.targetLiveMean n ζ k g.value) (hε : 0 < ε) :
    let Z := ∫ y, g.value y ∂P.prior
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (P.targetLaw n).real {ζ | ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
        let k := g.index δ n ζ
        (ε ≤ |remainingWeight n k / δ - Z| ∨
         ε ≤ |(k : ℝ) / population n + Real.log δ + Real.log Z| ∨
         ε ≤ |g.observed δ g.value n ζ - Z|)} ≤ C / Real.sqrt (population n)^p := by
  intro Z
  have hz : 0 < Z := by
    have hi : Integrable g.value P.prior := Integrable.of_bound g.measurable.aestronglyMeasurable
      1 (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (g.pos y).le]; exact hb y)
    unfold Z
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (g.pos x).le) hi,
      show Function.support g.value = Set.univ from Set.eq_univ_of_forall fun x =>
        (g.pos x).ne',measure_univ]
    exact zero_lt_one
  obtain ⟨b,hb0,hlog⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log hz.ne') ε hε
  let e := min ε b / 3
  have he : 0 < e := by unfold e; positivity
  have he' : 3 * e = min ε b := by unfold e; ring
  obtain ⟨H,hH,h⟩ := P.liveMean_tail hrev hpeak he
  refine ⟨min e (r H),lt_min he (Real.exp_pos _),fun p hp => ?_⟩
  obtain ⟨C,hC⟩ := h p hp
  obtain ⟨D,hD,hd⟩ := P.gridTotal_uniform_bound hrev g.measurable g.bounded.choose_spec he p hp
  refine ⟨D + |C|,by positivity,?_⟩
  filter_upwards [Shrinking.weight_one_tendsto.eventually (lt_mem_nhds
    (show 1-e < 1 by linarith))] with n hn
  rw [add_div]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add (hd n)
      ((hC n).trans (div_le_div_of_nonneg_right (le_abs_self C) (pow_nonneg (Real.sqrt_nonneg _) p)))))
  filter_upwards [hdead n] with ζ hζ
  rintro ⟨δ,hδ,hη,hbad⟩
  by_contra hnot
  have ht : ∀ j, |P.gridTotal g.value n ζ j - Z| < e := fun j =>
    lt_of_not_ge fun hj => hnot (Or.inl ⟨j,hj⟩)
  have hk := g.completed_lt_index hb hδ n ζ hζ hH (lt_min_iff.mp hη).2
  have hl : 1 - e < P.targetLiveMean n ζ (g.index δ n ζ) g.value :=
    lt_of_not_ge fun hx => hnot (Or.inr ⟨_,hk.le,hx⟩)
  have hx := (g.ratio_close hb hδ he (lt_min_iff.mp hη).1 n ζ hζ hn ht hl).trans_eq he'
  rcases hbad with ha|ha|ha
  · exact ha.not_gt (lt_min_iff.mp hx).1
  · have hl' := hlog (show dist (remainingWeight n (g.index δ n ζ) / δ) Z < b by
      rw [Real.dist_eq]; exact (lt_min_iff.mp hx).2)
    rw [Real.dist_eq, ← abs_neg, neg_sub, sub_eq_add_neg, add_comm] at hl'
    rw [Shrinking.time_eq_log_ratio _ _ hδ] at ha
    exact ha.not_gt hl'
  · rw [observed,P.targetTotalAt_grid] at ha
    exact ha.not_gt ((ht _).trans_le (by linarith [min_le_left ε b]))

end ParticleReview.Conull.Payoff
