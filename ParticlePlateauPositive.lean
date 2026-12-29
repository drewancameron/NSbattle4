module

public import ParticleSupportedMean
public import RefreshBackwardTime
import BirthVarianceSum
import Mathlib.Probability.Moments.Variance

/-! # Positive clock variance for every reversible schedule

The initial backward response has prior mean one. On the outer band of
mass at least r(δ), its value at starting time δ is zero by strict support.
Uniform time regularity makes its initial magnitude at most one half there.
The birth variances can only increase the resulting lower bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- A lower bound depending only on the level. The initial cloud alone
contributes at least a quarter of the prior probability of the outer band. -/
theorem clock_variance_lower (hrev : S.Reversible) (hH : 0 ≤ H) :
    (1 - r (min H (1 / (4 * Real.exp (2*H))))) / 4 ≤
      refreshXiCov M S.moves H (cutTest M (r H) (fun _ => 1)) H
        (cutTest M (r H) (fun _ => 1)) := by
  let δ := min H (1 / (4 * Real.exp (2*H)))
  have hδ : δ ∈ Icc 0 H := ⟨le_min hH (by positivity), min_le_left ..⟩
  let f := cutTest M (r H) (fun _ => 1)
  let U (s : ℝ) := refreshBackward M S.moves s H f
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      measurable_const measurable_const
  have bf (x) : |f x| ≤ 1 := by unfold f cutTest; split <;> simp
  have hz (x) (hx : r H ≤ M.mass x) : f x = 0 := ite_eq_right hx.not_gt
  have hsmall (x) (hx : r δ ≤ M.mass x) : |U 0 x| ≤ 1/2 := by
    have h := S.abs_backward_sub_le hf bf (s := 0) ⟨le_rfl,hH⟩ hδ x
    rw [backward_eq_zero_of_mass_ge S hδ.1 hδ.2 hz x hx, sub_zero, zero_sub, abs_neg,
      abs_of_nonneg hδ.1] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (min_le_right H _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  obtain ⟨hm, ⟨B,hB⟩, _⟩ := S.backward_testCurve_on_horizon
    (⟨H,hH,le_rfl⟩ : ClockInterval H) f hf ⟨1,bf⟩
  have h0 : (0 : ℝ) ∈ Icc 0 H := ⟨le_rfl,hH⟩
  have hu : MemLp (U 0) 2 M.prior :=
    .of_bound (hm 0 h0).aestronglyMeasurable B (ae_of_all _ (hB 0 h0))
  have hmean : (∫ x, U 0 x ∂M.prior) = 1 := by
    have h : fluidLiveMean M 0 (U 0) = 1 :=
      (fluidLiveMean_backward_cut S hrev le_rfl hH measurable_const (fun _ => abs_one.le)).trans
        (fluidLiveMean_one M hH)
    simpa [fluidLiveMean, r, cutTest, M.mass_lt_one] using h
  let A := {x | M.mass x < r δ}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have ha : M.prior.real Aᶜ = 1 - r δ := by
    rw [probReal_compl_eq_one_sub hA, prior_mass_cut M (a := r δ)
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ.1)⟩]
  have hprior : testCov (fun h => ∫ x, h x ∂M.prior) (U 0) (U 0) =
      ∫ x, (U 0 x - 1)^2 ∂M.prior := by
    rw [show testCov (fun h => ∫ x, h x ∂M.prior) (U 0) (U 0) = variance (U 0) M.prior by
      simp only [testCov, variance_eq_sub hu, pow_two, Pi.mul_apply]]
    rw [variance_eq_integral hu.aemeasurable,hmean]
  have hi : Integrable (fun x => (U 0 x - 1)^2) M.prior :=
    (hu.sub (memLp_const 1)).integrable_sq
  rw [refreshXiCov, min_self, hprior]
  refine le_add_of_le_of_nonneg ?_ ?_
  · calc
      _ = (1/2:ℝ)^2 * M.prior.real Aᶜ := by rw [ha]; unfold δ; ring
      _ ≤ ∫ x in Aᶜ, (U 0 x - 1)^2 ∂M.prior := by
        refine setIntegral_ge_of_const_le_real hA.compl (measure_ne_top _ _)
          (fun x hx => ?_) hi.integrableOn
        have h := (le_abs_self _).trans (hsmall x (le_of_not_gt hx))
        rw [← neg_sq (U 0 x - 1)]
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)
  · apply setIntegral_nonneg measurableSet_Ioo
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    exact (fluidLiveVariance_bounds M hH ⟨s,hs'⟩ (hm s hs') (hB s hs')).1

/-- Every strictly positive level has nondegenerate clock fluctuations,
including for reducible schedules. -/
theorem clock_variance_pos (hrev : S.Reversible) (hH : 0 < H) :
    0 < refreshXiCov M S.moves H (cutTest M (r H) (fun _ => 1)) H
      (cutTest M (r H) (fun _ => 1)) := by
  apply lt_of_lt_of_le _ (clock_variance_lower S hrev hH.le)
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (lt_min hH (by positivity))))) (by norm_num)

end ParticleReview
