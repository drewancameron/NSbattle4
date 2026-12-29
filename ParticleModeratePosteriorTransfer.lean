module

public import ParticleModeratePosteriorError
import all ParticleLatePosteriorExceptional

/-! # Posterior fit moments from a well-conditioned evidence denominator

The corrected G3 score has a bounded-mark representation away from
small evidence. The exceptional part is controlled at the requested
moment order, without any restriction on the report index.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d p : ℕ} {M : Model d} {f : Point d → ℝ} {B V C L : ℝ}
  {U : ∀ n, Noise M.toSamplerData n → ℝ} {k : EventRule M}

theorem posteriorVariance_lp_of_excess (hp : 0 < p)
    (bf : ∀ x, |f x| ≤ B) (h : PosteriorConsistent M U V)
    (hu : ∀ n ω, |U n ω| ≤ gridPosteriorVariance M f n ω (k n ω))
    {r : ℕ} (hC : 0 ≤ C)
    (hx : ∀ n, ∃ X : Noise M.toSamplerData n → ℝ,
      Integrable X (runLaw M.toSamplerData n) ∧ (∀ ω, 0 ≤ X ω) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤ L / population n ∧
      ∀ ω, |U n ω|^p ≤ C * population n ^ r + X ω)
    (hgram : ∀ B : ℝ, ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ U : Noise M.toSamplerData n → ℝ, Measurable U →
      (∀ ω, ∃ (f : Point d → ℝ) (k : ℕ), (∀ x, |f x| ≤ B) ∧
        |U ω| ≤ lateCov (.gaussian M) f f n ω k k) →
      MemLp U (↑(2*p:ℕ)) (runLaw M.toSamplerData n) ∧
      lpNorm U (↑(2*p:ℕ)) (runLaw M.toSamplerData n) ≤ K) :
    FitLp M U V p := by
  let S := RefreshSchedule.gaussian M
  let A := fun n => {ω | ∃ j, M.evidence / 2 ≤ |gridTotal S M.likelihood n ω j - M.evidence|}
  let Y := fun n => (A n)ᶜ.indicator (U n)
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hL := EvidenceBounds.likelihood M
  have hr := RefreshSchedule.gaussian_reversible M
  have hm n : MeasurableSet (A n) :=
    measurableSet_gridTotal_deviation S hL.meas (M.evidence / 2) n
  have hy : PosteriorConsistent M Y V := mean_outside h hm
    (gridTotal_uniform_lln S hr hL.meas hL.bound.choose_spec (half_pos hZ))
  have hB := (abs_nonneg _).trans (bf 0)
  have hfit : FitLp M Y V p := by
    apply hy.lp hp
    obtain ⟨K,hK⟩ := hgram (2*B/(M.evidence/2))
    refine ⟨K,?_⟩
    filter_upwards [hK] with n hn
    apply hn _ (hy.meas n)
    intro ω
    by_cases hw : ω ∈ (A n)ᶜ
    · unfold Y
      rw [indicator_of_mem hw]
      have hz : M.evidence/2 ≤ gridTotal S M.likelihood n ω (k n ω) := by
        have hh : |gridTotal S M.likelihood n ω (k n ω) - M.evidence| < M.evidence/2 :=
          lt_of_not_ge fun h' => hw ⟨k n ω,h'⟩
        linarith only [(abs_lt.mp hh).1]
      obtain ⟨g,bg,hg⟩ := posterior_score_representation M bf n ω (k n ω)
      exact ⟨g,k n ω,fun x => (bg x).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hZ) hz),(hu n ω).trans_eq hg⟩
    · refine ⟨fun _ => 0,0,fun x => by rw [abs_zero]; positivity,?_⟩
      unfold Y
      rw [indicator_of_notMem hw,abs_zero,lateCov]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (by unfold population; positivity)
  obtain ⟨D,_,hd⟩ := gridTotal_uniform_bound S hr hL.meas hL.bound.choose_spec
    (half_pos hZ) (2*(r+1)) (by omega)
  refine fit_remove_event hp h.meas hm hfit hC ⟨D,?_⟩ hx
  intro n
  have hn := hd n
  rw [pow_mul,Real.sq_sqrt (show 0 ≤ population n by unfold population; positivity)] at hn
  exact hn

theorem posterior_capped_consistent
    (h : PosteriorConsistent M U V) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    PosteriorConsistent M (fun n ω => min (U n ω) (T n)) V := by
  refine ⟨fun n => (h.meas n).min measurable_const,fun ε hε => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.tends ε hε) (.of_forall fun _ => bot_le)
  filter_upwards [hT.eventually (eventually_ge_atTop V)] with n hn
  apply measure_mono
  intro ω hω
  change ε ≤ |min (U n ω) (T n) - V| at hω
  change ε ≤ |U n ω - V|
  rcases le_total (U n ω) (T n) with hu|hu
  · rwa [min_eq_left hu] at hω
  · rw [min_eq_right hu,abs_of_nonneg (sub_nonneg.mpr hn)] at hω
    exact hω.trans ((sub_le_sub_right hu _).trans (le_abs_self _))

end ParticleReview.Shrinking
