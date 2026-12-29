module

public import ParticleLateIndex
public import ParticleLateScoreFit
public import ParticleLateTransferCLT

/-! # Studentization for late signed totals

The G3 fit may be evaluated at a different index from the numerator on
the same row. Both the actual variance comparison and the studentized law
require a positive limiting variance. The CLT and absolute consistency of
the fit allow zero variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {f : Point d → ℝ} {B : ℝ}
  {Y : ∀ n, Noise M.toSamplerData n → ℝ} {J : ∀ n, Noise M.toSamplerData n → ℕ}

/-- The same variance controls the late total and the fitted covariance.
The ratio uses the actual row variance of the selected total. -/
structure LateMarkLimits (S : RefreshSchedule M) (f : Point d → ℝ)
    (Y : ∀ n, Noise M.toSamplerData n → ℝ) (J : ∀ n, Noise M.toSamplerData n → ℕ)
    (V : ℝ) : Prop where
  nonneg : 0 ≤ V
  limit : Tendsto (fun l : ℕ => scheduledTotalVariance S l f) atTop (𝓝 V)
  clt : TendstoInDistribution (fun n ω => Real.sqrt (population n) *
    (Y n ω - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
    (gaussianReal 0 V.toNNReal)
  bias : Tendsto (fun n => Real.sqrt (population n) *
    ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - ∫ x, f x ∂M.prior)) atTop (𝓝 0)
  variance : Tendsto (fun n => population n * ProbabilityTheory.variance (Y n)
    (runLaw M.toSamplerData n)) atTop (𝓝 V)
  fit : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
    ε ≤ |lateCov S f f n ω (J n ω) (J n ω) - V|}) atTop (𝓝 0)
  ratio : 0 < V → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
    ε ≤ |(lateCov S f f n ω (J n ω) (J n ω) / population n) /
      ProbabilityTheory.variance (Y n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0)
  pivot : 0 < V → TendstoInDistribution (fun n ω => (Y n ω - ∫ x, f x ∂M.prior) /
    (Real.sqrt (lateCov S f f n ω (J n ω) (J n ω)) / Real.sqrt (population n)))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

/-- The numerator is any signed statistic approximated by the fixed-time
totals. The fit may use a measurable late event chosen from the full row. -/
theorem LateApprox.marked (h : LateApprox S f Y) (hrev : S.Reversible)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (hm : ∀ n, Measurable (J n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) :
    ∃ V, LateMarkLimits S f Y J V := by
  obtain ⟨V,hV,hv,hclt,hbias,hvar⟩ := h.clt hrev hf bf
  have hfit := lateCov_moving S hrev hf bf hv hl
  refine ⟨V,hV,hv,hclt,hbias,hvar,hfit,?_,?_⟩
  · intro hp ε hε
    simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
      (fun n ω => lateCov S f f n ω (J n ω) (J n ω)) _ hp hvar hfit ε hε
  · intro hp
    have hmV n : Measurable (fun ω => lateCov S f f n ω (J n ω) (J n ω)) :=
      measurable_g3TotalCov_at_index S hf hf n (hm n)
    simpa only [div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
      studentized_gaussian_rows hp hclt hmV hfit

/-- Select the total and its fit at the same late event. -/
theorem UniformLate.marked (h : UniformLate S f) (hrev : S.Reversible)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (hm : ∀ n, Measurable (J n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) :
    ∃ V, LateMarkLimits S f (fun n ω => gridTotal S f n ω (J n ω)) J V :=
  (h.index hf bf hm hl).marked hrev hf bf hm hl

/-- Arbitrarily small positive tolerances at the uncapped likelihood stop.
The signed mark need not agree with the stopping payoff. -/
theorem UniformLate.marked_stop (h : UniformLate S f) (hrev : S.Reversible)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∃ V, LateMarkLimits S f (fun n ω => gridTotal S f n ω (S.stopIndex n ω (δ n)))
      (fun n ω => S.stopIndex n ω (δ n)) V := by
  refine h.marked hrev hf bf (fun n => S.measurable_stopIndex n (hδ n)) ?_
  intro l
  filter_upwards [eventually_completed_lt_index S hδ hd (Nat.cast_nonneg (α := ℝ) l)] with n hn
  simpa only [index,PositivePayoff.likelihood_index] using fun ω => (hn ω).le

/-- Both quantities at any diverging deterministic horizon. -/
theorem UniformLate.marked_horizon (h : UniformLate S f) (hrev : S.Reversible)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    ∃ V, LateMarkLimits S f (fun n => totalAt S (T n) f n) (fun n _ => completed n (T n)) V := by
  refine h.marked hrev hf bf (J := fun n _ => completed n (T n)) (fun _ => measurable_const) ?_
  intro l
  filter_upwards [ht.eventually (eventually_ge_atTop (l:ℝ))] with n hn
  exact fun _ => Nat.floor_mono (mul_le_mul_of_nonneg_left hn (by unfold population; positivity))

end ParticleReview.Shrinking
