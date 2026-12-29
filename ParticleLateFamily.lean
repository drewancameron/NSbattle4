module

public import ParticleLateFamilyHorizon
public import ParticleShrinkingLaw
import RefreshGaussianRows

/-! # Largest live family through the strict Gaussian stop

The maximum runs over every original founder and every event,
including the first strict hit. The logarithmic cost of testing
unrestricted family records is avoided by counting only the records
that can still be live in the current time window.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- A quantitative bound uniform in the requested fraction and
the deterministic tolerance chosen on each row. -/
theorem gaussian_stopped_family_bound (M : Model d) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ n in atTop, ∀ {δ ε : ℝ},
      0 < δ → δ < η → 1 ≤ population n * δ → 0 < ε →
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ (RefreshSchedule.gaussian M).stopIndex n ω δ,
        ∃ i, ε * population n ≤ familyLiveCount (.gaussian M) n j i ω} ≤
      C * (1 + 1 / ε^2) / (population n * δ) := by
  let S := RefreshSchedule.gaussian M
  let B := 1 + |Real.log M.evidence|
  obtain ⟨A,hA,ha⟩ := gaussian_live_family_bound M
  obtain ⟨η,hη,h⟩ := uniform_bound S (RefreshSchedule.gaussian_reversible M) one_pos
  obtain ⟨D,hD,hd⟩ := h 2 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨D + A * Real.exp B,min η 1,by positivity,lt_min hη one_pos,?_⟩
  filter_upwards [ha,hd,(Real.tendsto_log_atTop.comp hN).eventually
    (eventually_ge_atTop B)] with n hn hu hl
  intro δ ε hδ hs h1 hε
  have hp : 0 < population n := by unfold population; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hδ1 := (lt_min_iff.mp hs).2.le
  have hg := Real.log_nonneg h1
  rw [Real.log_mul hp.ne' hδ.ne'] at hg
  change B ≤ Real.log (population n) at hl
  have ht : 0 ≤ B - Real.log δ :=
    sub_nonneg.mpr ((Real.log_nonpos hδ.le hδ1).trans hb)
  have hw := hn ht (by linarith) hε
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hu hw).trans ?_))
  · rintro ω ⟨j,hj,i,hbig⟩
    by_cases hjk : j ≤ completed n (B - Real.log δ)
    · exact Or.inr ⟨j,hjk,i,hbig⟩
    have hk : completed n (B - Real.log δ) + 1 ≤ S.stopIndex n ω δ :=
      (Nat.lt_of_not_ge hjk).trans_le hj
    have hv : B - Real.log δ < (S.stopIndex n ω δ : ℝ) / population n := by
      rw [lt_div_iff₀ hp,mul_comm]
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hk)
    refine Or.inl ⟨δ,hδ,(lt_min_iff.mp hs).1,Or.inr (Or.inl ?_)⟩
    apply le_trans _ (le_abs_self _)
    unfold B at hv
    linarith only [hv,neg_le_abs (Real.log M.evidence)]
  · rw [Real.sq_sqrt hp.le,Real.exp_sub,Real.exp_log hδ,add_mul D,add_div]
    apply add_le_add
    · exact (div_le_div_of_nonneg_left hD (mul_pos hp hδ)
        (mul_le_of_le_one_right hp.le hδ1)).trans
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right hD
          (le_add_of_nonneg_right (by positivity))) (mul_pos hp hδ).le)
    · exact le_of_eq (by ring)

/-- For every vanishing positive tolerance with Nδ tending to infinity,
the largest live fraction of a single founder is negligible in probability
over the full stopped history. -/
theorem gaussian_stopped_family_sublinear (M : Model d) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hl : Tendsto (fun n => population n * δ n) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ j ≤ (RefreshSchedule.gaussian M).stopIndex n ω (δ n), ∃ i,
        ε * population n ≤ familyLiveCount (.gaussian M) n j i ω}) atTop (𝓝 0) := by
  obtain ⟨C,η,_,hη,hh⟩ := gaussian_stopped_family_bound M
  refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
    (hl.const_div_atTop (C * (1 + 1 / ε^2)))
  filter_upwards [hh,hd.eventually_lt_const hη,hl.eventually (eventually_ge_atTop 1)]
    with n hn hs h1
  exact hn (hδ n) hs h1 hε

end ParticleReview.Shrinking
