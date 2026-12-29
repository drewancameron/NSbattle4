module

public import ParticleShrinkingSqueeze
public import ParticleShrinkingTotal
public import ParticleShrinkingLive

/-! # Remaining weight at a vanishing tolerance

One pair of exceptional events controls all sufficiently small positive
tolerances on a row. Neither the number of decisions nor the reciprocal
of the tolerance needs an upper bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε δ : ℝ}

theorem ratio_close (hδ : 0 < δ) (hε : 0 < ε) (hd : δ < ε)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hq : 1 - ε < remainingWeight n 1)
    (ht : ∀ j, |gridTotal S M.likelihood n ω j - M.evidence| < ε)
    (hl : 1 - ε < S.liveMean n ω (index S hδ n ω) M.likelihood) :
    |remainingWeight n (index S hδ n ω) / δ - M.evidence| < 3 * ε := by
  let k := index S hδ n ω
  let D := (PositivePayoff.likelihood M).dead S n ω
  have hk : 1 ≤ k := ((PositivePayoff.likelihood M).index_spec S hδ n ω).1
  have hZ : M.evidence ≤ 1 := (integral_mono M.integrable_likelihood
    (integrable_const (1:ℝ)) M.likelihood_le_one).trans_eq (by simp)
  have hw := weight_le S hδ n ω
  have hw0 : 0 < remainingWeight n k := Real.exp_pos _
  have hq0 : 0 ≤ remainingWeight n 1 := (Real.exp_pos _).le
  have hq1 : remainingWeight n 1 ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  obtain ⟨h1,h2⟩ := ratio_bounds S hδ n ω
  refine ratio_squeeze hZ hε hq0 hq1 hq (hw.trans_lt hd) (div_pos hw0 hδ).le
    ((div_le_one hδ).mpr hw) hl (ht (k-1)) (ht k) ?_ ?_
  · change remainingWeight n 1 * (D (k-1) +
      remainingWeight n (k-1) * S.liveMean n ω (k-1) M.likelihood) - remainingWeight n k ≤ _
    rw [mul_add, ← mul_assoc, weight_pred n k hk]
    exact (sub_le_iff_le_add.mpr (add_le_add h1
      (mul_le_of_le_one_right hw0.le (liveMean_le_one S n ω (k-1)))))
  · exact ((lt_div_iff₀ (liveMean_pos S n ω k)).mp h2).le.trans
      (le_add_of_nonneg_right (mul_pos hw0 (liveMean_pos S n ω k)).le)

/-- All tolerances in the interval (0,η) on the same trajectory. The
exceptional set is bounded using outer probability, with a common
measurable superset independent of the chosen tolerance. -/
theorem ratio_uniform_bound (hrev : S.Reversible) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
        ε ≤ |remainingWeight n (S.stopIndex n ω δ) / δ - M.evidence|} ≤
      C / Real.sqrt (population n)^p := by
  let e := ε/3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨H,hH,h⟩ := liveMean_likelihood_tail S hrev he
  refine ⟨min e (r H),lt_min he (Real.exp_pos _),fun p hp => ?_⟩
  obtain ⟨C,hC⟩ := h p hp
  obtain ⟨D,hD,hd⟩ := gridTotal_uniform_bound S hrev
    M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded he p hp
  refine ⟨D + |C|,by positivity,?_⟩
  filter_upwards [weight_one_tendsto.eventually (lt_mem_nhds (show 1-e < 1 by linarith))]
    with n hn
  rw [add_div]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (hd n) ((hC n).trans (div_le_div_of_nonneg_right (le_abs_self C)
      (pow_nonneg (Real.sqrt_nonneg _) p)))))
  rintro ω ⟨δ,hδ,hη,hbad⟩
  rw [← PositivePayoff.likelihood_index S hδ] at hbad
  by_contra hnot
  have ht : ∀ j, |gridTotal S M.likelihood n ω j - M.evidence| < e := fun j =>
    lt_of_not_ge fun hj => hnot (Or.inl ⟨j,hj⟩)
  have hk := completed_lt_index S hδ hH (lt_min_iff.mp hη).2 n ω
  have hl : 1 - e < S.liveMean n ω (index S hδ n ω) M.likelihood :=
    lt_of_not_ge fun hx => hnot (Or.inr ⟨_,hk.le,hx⟩)
  have hx := ratio_close S hδ he (lt_min_iff.mp hη).1 n ω hn ht hl
  exact hbad.not_gt (hx.trans_eq (by unfold e; ring))

end ParticleReview.Shrinking
