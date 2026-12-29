module

public import ParticleModeratePosteriorTransfer
public import ParticleModeratePosteriorRelative
public import ParticleModerateFitBound

/-! # Lᵖ consistency of the observed posterior variance fit

For p a positive integer the unmodified fit admits a sufficient prior
inverse likelihood moment of order 2p+1. Capping only the variance
estimate at a growing population power removes this assumption. All
stopping events use the original strict, uncapped rule.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d p m : ℕ} (M : Model d) {f : Point d → ℝ} {B V δ t : ℝ} {k : EventRule M}

theorem gridPosteriorVariance_lp (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior)
    (bf : ∀ x, |f x| ≤ B)
    (h : PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V) :
    FitLp M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V p := by
  obtain ⟨r,C,L,hC,hx⟩ := posterior_power_excess M hi bf
  refine posteriorVariance_lp_of_excess (k := k) hp bf h
    (fun n ω => (abs_of_nonneg (gridPosteriorVariance_nonneg ..)).le) (r := r) (L := L) hC
    ?_ (fun b => gram_lp (.gaussian M) b (by positivity : 0 < 2*p))
  intro n
  obtain ⟨X,he,hn,hu,hb⟩ := hx n
  refine ⟨X,he,hn,hu,fun ω => ?_⟩
  rw [abs_of_nonneg (gridPosteriorVariance_nonneg ..)]
  exact hb ω _

theorem gridPosteriorVariance_power_cap_lp (hp : 0 < p) (bf : ∀ x, |f x| ≤ B)
    (h : PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V)
    {q : ℕ} (hq : 0 < q) :
    FitLp M (fun n ω => min (gridPosteriorVariance M f n ω (k n ω)) (population n ^ q)) V p := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hc := posterior_capped_consistent h ((tendsto_pow_atTop hq.ne').comp hN)
  have he (n ω) : |min (gridPosteriorVariance M f n ω (k n ω)) (population n^q)| =
      min (gridPosteriorVariance M f n ω (k n ω)) (population n^q) :=
    abs_of_nonneg (le_min (gridPosteriorVariance_nonneg ..) (by unfold population; positivity))
  refine posteriorVariance_lp_of_excess (k := k) hp bf hc
    (fun n ω => (he n ω).le.trans (min_le_left ..)) (r := q*p) (L := 0) zero_le_one
    ?_ (fun b => gram_lp (.gaussian M) b (by positivity : 0 < 2*p))
  intro n
  refine ⟨fun _ => 0,integrable_const _,fun _ => le_rfl,by simp,fun ω => ?_⟩
  rw [one_mul,add_zero,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ((he n ω).le.trans (min_le_right ..)) _

theorem gridPosteriorVariance_capped_lp (hp : 0 < p) (bf : ∀ x, |f x| ≤ B)
    (h : PosteriorConsistent M (fun n ω => gridPosteriorVariance M f n ω (k n ω)) V) :
    FitLp M (fun n ω => min (gridPosteriorVariance M f n ω (k n ω)) (population n ^ 6)) V p :=
  gridPosteriorVariance_power_cap_lp M hp bf h (by decide)

theorem gridPosteriorVariance_stopped_lp (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t) :
    FitLp M (fun n ω => gridPosteriorVariance M f n ω (stopIndex M.toSamplerData n ω δ))
      (scheduledTotalVariance (.gaussian M) t (posteriorInfluence M f)) p :=
  gridPosteriorVariance_lp M hp hi bf (gridPosteriorVariance_stopped M hf bf hδ ht heq)

theorem gridPosteriorVariance_late_lp (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    FitLp M (fun n ω => gridPosteriorVariance M f n ω (k n ω))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M f)) p :=
  gridPosteriorVariance_lp M hp hi bf (gaussian_late_posterior_moments M hf bf hm hl).1.fit

theorem gridPosteriorVariance_shrinking_lp (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    FitLp M (fun n ω => gridPosteriorVariance M f n ω (stopIndex M.toSamplerData n ω (δ n)))
      (lateMarkVariance (.gaussian M) (posteriorInfluence M f)) p :=
  gridPosteriorVariance_late_lp M hp hi hf bf (fun _ => measurable_stopIndex ..)
    (gaussian_late_stop M hδ hd)

theorem G3PosteriorInference.fit_lp {M : Model d} {F : Fin m → Point d →ᵇ ℝ}
    {c : Fin m → ℝ} {k : EventRule M} (h : G3PosteriorInference M F c k V) (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior) :
    FitLp M (fun n ω => posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω))) V p := by
  have hb := continuousContrast_bb F c
  simp only [← gridPosteriorVariance_contrast]
  apply gridPosteriorVariance_lp M hp hi hb.bound.choose_spec
  simp only [gridPosteriorVariance_contrast]
  exact h.limits.fit

theorem G3PosteriorInference.fit_capped_lp {M : Model d} {F : Fin m → Point d →ᵇ ℝ}
    {c : Fin m → ℝ} {k : EventRule M} (h : G3PosteriorInference M F c k V) (hp : 0 < p) :
    FitLp M (fun n ω => min (posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω)))
      (population n^6)) V p := by
  have hb := continuousContrast_bb F c
  simp only [← gridPosteriorVariance_contrast]
  apply gridPosteriorVariance_capped_lp M hp hb.bound.choose_spec
  simp only [gridPosteriorVariance_contrast]
  exact h.limits.fit

theorem G3PosteriorInference.ratio_lp {M : Model d} {F : Fin m → Point d →ᵇ ℝ}
    {c : Fin m → ℝ} {k : EventRule M} (h : G3PosteriorInference M F c k V) (hp : 0 < p)
    (hi : Integrable (fun x => (M.likelihood x)⁻¹^(2*p+1)) M.prior) :
    FitLp M (fun n ω => (posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω)) / population n) /
        ProbabilityTheory.variance (fun ξ => ∑ i, c i * completedPosterior M F n ξ (k n ξ) i)
          (runLaw M.toSamplerData n)) 1 p :=
  (h.fit_lp hp hi).relative hp h.limits.variance h.positive.ne'

theorem G3PosteriorInference.ratio_capped_lp {M : Model d} {F : Fin m → Point d →ᵇ ℝ}
    {c : Fin m → ℝ} {k : EventRule M} (h : G3PosteriorInference M F c k V) (hp : 0 < p) :
    FitLp M (fun n ω => (min (posteriorContrastVariance c (g3PosteriorCov M F n ω (k n ω)))
        (population n ^ 6) / population n) /
        ProbabilityTheory.variance (fun ξ => ∑ i, c i * completedPosterior M F n ξ (k n ξ) i)
          (runLaw M.toSamplerData n)) 1 p :=
  (h.fit_capped_lp hp).relative hp h.limits.variance h.positive.ne'

end ParticleReview.Shrinking
