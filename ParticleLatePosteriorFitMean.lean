module

public import ParticleLatePosteriorExceptional
public import ParticleLatePosteriorG3Fixed

/-! # Mean convergence of the fitted posterior variance

The observed score uses the same reported evidence and posterior
mean as the estimate. A finite inverse fourth likelihood moment is
sufficient for the uncapped fit. Capping only the scaled variance at
the sixth power of the population gives a version without this moment
condition. Neither theorem caps the stopping event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d p : ℕ} (M : Model d) {f : Point d → ℝ} {B V δ t : ℝ} {k : EventRule M}

theorem gridPosteriorVariance_mean
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^4) M.prior)
    (bf : ∀ x, |f x| ≤ B)
    (h : PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V) :
    G3MeanConsistency M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V := by
  refine posteriorVariance_mean_of_excess (k := k) bf h
    (fun n ω => (abs_of_nonneg (gridPosteriorVariance_nonneg ..)).le)
    (C := (16*B)^4) (L := ∫ x, (M.likelihood x)⁻¹^4 ∂M.prior) (by positivity) ?_
  intro n
  obtain ⟨X,hx,hn,he,hu⟩ := posteriorVariance_excess M hi bf n
  exact ⟨X,hx,hn,he.le,fun ω =>
    (abs_of_nonneg (gridPosteriorVariance_nonneg ..)).le.trans (hu ω _)⟩

theorem gridPosteriorVariance_stopped_mean
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^4) M.prior)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    G3MeanConsistency M
      (fun n ω => gridPosteriorVariance M f n ω (stopIndex M.toSamplerData n ω δ))
      (scheduledTotalVariance (.gaussian M) t (posteriorInfluence M f)) :=
  gridPosteriorVariance_mean M hi bf (gridPosteriorVariance_stopped M hf bf hδ ht heq)

theorem gridPosteriorVariance_late_mean
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^4) M.prior)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    G3MeanConsistency M (fun n ω => gridPosteriorVariance M f n ω (k n ω))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M f)) :=
  gridPosteriorVariance_mean M hi bf (gaussian_late_posterior_moments M hf bf hm hl).1.fit

theorem gridPosteriorVariance_shrinking_mean
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^4) M.prior)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    G3MeanConsistency M
      (fun n ω => gridPosteriorVariance M f n ω (stopIndex M.toSamplerData n ω (δ n)))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M f)) :=
  gridPosteriorVariance_late_mean M hi hf bf (fun _ => measurable_stopIndex ..)
    (gaussian_late_stop M hδ hd)

/-- This also uses the original G3 interface for a continuous contrast. -/
theorem G3PosteriorInference.fit_mean {M : Model d} {F : Fin p → Point d →ᵇ ℝ}
    {c : Fin p → ℝ} {k : EventRule M} (h : G3PosteriorInference M F c k V)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^4) M.prior) :
    G3MeanConsistency M
      (fun n ω => posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω))) V := by
  have hb := continuousContrast_bb F c
  simp only [← gridPosteriorVariance_contrast]
  apply gridPosteriorVariance_mean M hi hb.bound.choose_spec
  simp only [gridPosteriorVariance_contrast]
  exact h.limits.fit

theorem gridPosteriorVariance_capped_mean (bf : ∀ x, |f x| ≤ B)
    (h : PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V) :
    G3MeanConsistency M
      (fun n ω => min (gridPosteriorVariance M f n ω (k n ω)) (population n^6)) V := by
  let U := fun n ω => gridPosteriorVariance M f n ω (k n ω)
  have hc : PosteriorConsistent M (fun n ω => min (U n ω) (population n^6)) V := by
    refine ⟨fun n => (h.meas n).min measurable_const,fun ε hε => ?_⟩
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.tends ε hε) (.of_forall fun _ => bot_le)
    filter_upwards [(hN.eventually (eventually_ge_atTop V))] with n hn
    apply measure_mono
    intro ω hω
    change ε ≤ |min (U n ω) (population n ^ 6) - V| at hω
    change ε ≤ |U n ω - V|
    rcases le_total (U n ω) (population n ^ 6) with hu|hu
    · rwa [min_eq_left hu] at hω
    · have hv : V ≤ population n ^ 6 := hn.trans (le_self_pow₀
        (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]) (by decide))
      rw [min_eq_right hu,abs_of_nonneg (sub_nonneg.mpr hv)] at hω
      exact hω.trans ((sub_le_sub_right hu _).trans (le_abs_self _))
  have he (n ω) : |min (U n ω) (population n^6)| = min (U n ω) (population n^6) :=
    abs_of_nonneg (le_min (gridPosteriorVariance_nonneg ..) (by positivity))
  refine posteriorVariance_mean_of_excess (k := k) bf hc
    (fun n ω => (he n ω).le.trans (min_le_left ..)) (L := 0) zero_le_one ?_
  intro n
  refine ⟨fun _ => 0,integrable_const _,fun _ => le_rfl,by simp,fun ω => ?_⟩
  rw [he,one_mul,add_zero]
  exact min_le_right ..

/-- The variance cap is inactive simultaneously at all indices except
on an event with arbitrarily high polynomial decay in probability. -/
theorem gridPosteriorVariance_cap_bound (bf : ∀ x, |f x| ≤ B) (q : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ∃ j,
        population n ^ 6 < gridPosteriorVariance M f n ω j} ≤
        C / Real.sqrt (population n)^q := by
  let S := RefreshSchedule.gaussian M
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hL := EvidenceBounds.likelihood M
  obtain ⟨C,hC,h⟩ := gridTotal_uniform_bound S (RefreshSchedule.gaussian_reversible M)
    hL.meas hL.bound.choose_spec (half_pos hZ) q hq
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop ((16*B)^2 * (M.evidence / 2)⁻¹^2))]
    with n hn
  refine (measureReal_mono ?_).trans (h n)
  rintro ω ⟨j,hj⟩
  refine ⟨j,le_of_not_gt fun hh => hj.not_ge ?_⟩
  let z := gridTotal S M.likelihood n ω j
  have hz : M.evidence / 2 ≤ z := by
    change |z - M.evidence| < M.evidence / 2 at hh
    linarith only [(abs_lt.mp hh).1]
  have hp := (half_pos hZ).trans_le hz
  have hw := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ (half_pos hZ) hz) 2
  refine (gridPosteriorVariance_bound M bf n ω j).trans ?_
  rw [mul_pow _ (population n),mul_right_comm,show (6:ℕ) = 4 + 2 by decide,pow_add]
  have h1 : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h4 : population n ≤ population n ^ 4 := le_self_pow₀ h1 (by decide)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans
    (hn.trans h4)) (sq_nonneg _)

end ParticleReview.Shrinking
