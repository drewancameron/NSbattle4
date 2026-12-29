module

public import ParticleTimeMomentLog
public import ParticleTimeMomentLower
public import ParticleTimeMomentTail
import ParticleAdaptiveOracle

/-! # A sufficient condition on the prior for actual time moments

Integrability of any positive power of the absolute log likelihood
suffices for the polynomial tail condition. For potentials of polynomial
growth, the prior second moment already present in the model implies it.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- A polynomial upper bound on the prior tail of minus log likelihood. -/
def PriorLogTail : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ z : ℝ, 1 ≤ z →
    M.prior.real {x | z ≤ |log (M.likelihood x)|} ≤ C / z^a

theorem priorLogTail_of_moment {s : ℝ} (hs : 0 < s)
    (hi : Integrable (fun x => |log (M.likelihood x)| ^ s) M.prior) :
    PriorLogTail M := by
  let f := fun x => |log (M.likelihood x)| ^ s
  have hn (x) : 0 ≤ f x := rpow_nonneg (abs_nonneg _) _
  have hp : 0 ≤ ∫ x, f x ∂M.prior := integral_nonneg (fun x => hn x)
  refine ⟨s, (∫ x, f x ∂M.prior)+1,hs,by positivity,fun z hz => ?_⟩
  have hz' := zero_lt_one.trans_le hz
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (z^s)
  refine (measureReal_mono ?_).trans ((le_div_iff₀' (rpow_pos_of_pos hz' s)).mpr
    (hm.trans (le_add_of_nonneg_right zero_le_one)))
  exact fun _ h => rpow_le_rpow hz'.le h hs.le

theorem priorLogTail_of_potential {s : ℝ} (hs : 0 < s)
    (hi : Integrable (fun x => (M.V x)^s) M.prior) : PriorLogTail M := by
  have hb := M.b_pos
  apply priorLogTail_of_moment M (div_pos hs hb)
  refine hi.mono' (((continuous_abs.measurable.comp (PositivePayoff.likelihood M).measurable.log).pow_const
    (s / M.b)).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have hn := M.V_nonneg x
  have hp : 0 ≤ M.V x / 2 := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),Model.likelihood,
    log_exp,abs_neg,abs_of_nonneg (rpow_nonneg hp _),← rpow_mul hp,mul_div_cancel₀ _ hb.ne']
  exact rpow_le_rpow hp (half_le_self hn) hs.le

/-- Allows an arbitrary positive real growth exponent. -/
theorem priorLogTail_of_growth {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (h : ∀ x, M.V x ≤ A * (1 + ‖x‖ ^ 2)^s) : PriorLogTail M := by
  apply priorLogTail_of_potential M (inv_pos.mpr hs)
  have hi := ((integrable_const (μ := M.prior) (1:ℝ)).add
    (oraclePrior_secondMoment M)).const_mul (A^s⁻¹)
  refine hi.mono' ((M.V_smooth.continuous.measurable.pow_const s⁻¹).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (M.V_nonneg x) _)]
  refine (rpow_le_rpow (M.V_nonneg x) (h x) (inv_pos.mpr hs).le).trans_eq ?_
  rw [mul_rpow hA.le (by positivity),← rpow_mul (by positivity),mul_inv_cancel₀ hs.ne',rpow_one]
  rfl

/-- Control the log of every completed total, with a single exceptional
event per threshold and row. The starting row may depend on the prior. -/
theorem time_log_total_tail_of_prior (h : PriorLogTail M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      (runLaw M.toSamplerData n).real {ω | ∃ k, y ≤ sqrt (population n) *
        |log (gridTotal (.gaussian M) M.likelihood n ω k) - log M.evidence|} ≤ C / y ^ 3 := by
  obtain ⟨C,hC,hc⟩ := time_log_lower_tail M h
  apply time_log_total_tail_of_lower M hC.le
  filter_upwards [hc] with n hn
  intro z hz
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (hn z hz).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hC.le hN)
    (by positivity))

theorem time_log_tail_of_prior {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (h : PriorLogTail M) :
    CubicTail (runLaw M.toSamplerData) (fun n ω =>
      sqrt (population n) * |log (normalizedRemainder M δ n ω) - log M.evidence|) :=
  time_log_tail_of_total M hδ (time_log_total_tail_of_prior M h)

end ParticleReview.Shrinking
