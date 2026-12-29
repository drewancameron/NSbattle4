module

public import ParticleLateFounderLower
public import ParticleLateFamily

/-! # The sharp condition for negligible live families through the strict stop

The small-family property concerns the maximum over the stopped
history. At bounded Nδ the proof tests a deterministic earlier event.
It does not assume that the same family remains large at the hit. -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

theorem gaussian_family_macroscopic (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, population n * δ n ≤ D →
      1 - η ≤ (runLaw M.toSamplerData n).real {ω |
        ∃ j ≤ (RefreshSchedule.gaussian M).stopIndex n ω (δ n), ∃ i,
          ε * population n ≤ familyLiveCount (.gaussian M) n j i ω} := by
  let S := RefreshSchedule.gaussian M
  let b := max 0 (D * (M.evidence + 1))
  have hb : D * (M.evidence + 1) ≤ exp b :=
    (le_max_right ..).trans (le_trans (by linarith : b ≤ b+1) (add_one_le_exp _))
  obtain ⟨ε,he,hl⟩ := gaussian_family_population M (show 0 ≤ b from le_max_left ..) (half_pos hη)
  choose t ht heq _ using fun n => exists_unique_evidenceCrossing M (hδ n)
  have h := crossing_lln S (RefreshSchedule.gaussian_reversible M) hδ hd ht
    (fun n => (likelihood_gap_eq M _ _).mpr (heq n)) zero_lt_one
  refine ⟨ε,he,?_⟩
  filter_upwards [hl,h.eventually_lt_const (half_pos hη),edge_growth (-b)] with n hn hu hv
  intro hD
  have hp : 0 < population n := by unfold population; positivity
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let k := completed n (log (population n) + -b)
  have hw : δ n * (M.evidence + 1) ≤ remainingWeight n k := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hD (by positivity)).trans (hb.trans ?_)
    apply le_trans _ (mul_le_mul_of_nonneg_left hv.2 hp.le)
    rw [edge_volume,neg_neg]
  apply le_of_add_le_add_right (a := η/2)
  refine (show 1-η+η/2 = 1-η/2 by ring).le.trans (hn.trans ?_)
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add le_rfl hu.le))
  rintro ω ⟨i,hi⟩
  let K := S.stopIndex n ω (δ n)
  rcases le_or_gt k K with hK|hK
  · exact Or.inl ⟨k,hK,i,hi⟩
  have hk : remainingWeight n k ≤ remainingWeight n K :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Nat.cast_le.mpr hK.le)) (by positivity))
  have hs := (le_div_iff₀' (hδ n)).mpr (hw.trans hk)
  right
  exact Or.inr (Or.inl (le_trans (by linarith only [hs] :
    1 ≤ remainingWeight n K / δ n - M.evidence) (le_abs_self _)))

/-- For the fixed Gaussian walk, the largest live founder fraction
through the uncapped hit vanishes in probability exactly when Nδ diverges. -/
theorem gaussian_stopped_family_iff (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ j ≤ (RefreshSchedule.gaussian M).stopIndex n ω (δ n), ∃ i,
        ε * population n ≤ familyLiveCount (.gaussian M) n j i ω}) atTop (𝓝 0)) ↔
      Tendsto (fun n => population n * δ n) atTop atTop := by
  constructor
  · intro h
    apply tendsto_atTop.2
    intro D
    obtain ⟨ε,hε,he⟩ := gaussian_family_macroscopic M hδ hd D (half_pos one_pos)
    filter_upwards [he,(h ε hε).eventually_lt_const (show (0:ℝ) < 1-1/2 by norm_num)]
      with n hn hu
    exact le_of_not_gt fun hbad => hu.not_ge (hn hbad.le)
  · exact fun hl _ he => gaussian_stopped_family_sublinear M hδ hd hl he

end ParticleReview.Shrinking
