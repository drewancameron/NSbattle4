module

public import ParticleHorizonTailG3

/-! # Studentization of late completed totals

For a bounded signed Borel mark constant near the peak with positive
limiting variance, the G3 standard error uses the selected completed
event and the population N, including all extinct families. At a zero
fit the quotient evaluates to zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ}
  {b c B H : ℝ} {J : ∀ n, Noise M.toSamplerData n → ℕ}
  {Y : ∀ n, Noise M.toSamplerData n → ℝ}

/-- The fitted variance divided by N estimates the actual variance of
the reported total in relative error. -/
theorem lateTotal_variance_ratio (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) (hv : 0 < scheduledTotalVariance S H f)
    (hy : LateTotal S H f Y) (hJ : ∀ᶠ n in atTop, ∀ ω, completed n H ≤ J n ω)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(lateCov S f f n ω (J n ω) (J n ω) / population n) /
        variance (Y n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0) := by
  simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
    (fun n ω => lateCov S f f n ω (J n ω) (J n ω)) _ hv
    (lateTotal_clt S hrev hb hH hf bf hcut hy).2.2.2
    (lateCov_consistent S hrev hb hH hf bf hcut hJ) ε hε

/-- The reported total and the standard error may use distinct late
indices on the same stream, including an infinite total in the numerator. -/
theorem lateTotal_standardNormal (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) (hv : 0 < scheduledTotalVariance S H f)
    (hy : LateTotal S H f Y) (hm : ∀ n, Measurable (J n))
    (hJ : ∀ᶠ n in atTop, ∀ ω, completed n H ≤ J n ω) :
    TendstoInDistribution (fun n ω => (Y n ω - ∫ x, f x ∂M.prior) /
      (Real.sqrt (lateCov S f f n ω (J n ω) (J n ω)) / Real.sqrt (population n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have h := studentized_gaussian_rows hv (lateTotal_clt S hrev hb hH hf bf hcut hy).2.1
    (fun n => measurable_g3TotalCov_at_index S hf hf n (hm n))
    (lateCov_consistent S hrev hb hH hf bf hcut hJ)
  simpa only [lateCov,div_div_eq_mul_div,mul_comm (Real.sqrt _)] using h

/-- At the actual uncapped strict likelihood stop the tolerance may
approach zero arbitrarily fast or slowly. Both quantities use that stop. -/
theorem stoppedTotal_standardNormal (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) (hv : 0 < scheduledTotalVariance S H f)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω =>
      let k := S.stopIndex n ω (δ n)
      (gridTotal S f n ω k - ∫ x, f x ∂M.prior) /
        (Real.sqrt (lateCov S f f n ω k k) / Real.sqrt (population n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  refine lateTotal_standardNormal S hrev hb hH hf bf hcut hv
    (lateTotal_stopped S (hb.trans hH.le) hf bf hδ hd)
    (fun n => S.measurable_stopIndex n (hδ n)) ?_
  filter_upwards [eventually_completed_lt_index S hδ hd (hb.trans hH.le)] with n hn
  simpa only [index,PositivePayoff.likelihood_index] using fun ω => (hn ω).le

/-- Both the completed total and the fit use the growing horizon. -/
theorem horizonTotal_standardNormal (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) (hv : 0 < scheduledTotalVariance S H f)
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    TendstoInDistribution (fun n ω =>
      let k := completed n (T n)
      (totalAt S (T n) f n ω - ∫ x, f x ∂M.prior) /
        (Real.sqrt (lateCov S f f n ω k k) / Real.sqrt (population n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  refine lateTotal_standardNormal S hrev hb hH hf bf hcut hv (lateTotal_horizon S hf bf ht)
    (J := fun n _ => completed n (T n)) (fun _ => measurable_const) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop H)] with n hn
  exact fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity))

end ParticleReview.Shrinking
