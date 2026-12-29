module

public import ParticleFloorKernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.MeanInequalities

/-! # Prior integrability of powers of the reciprocal prior density

Weighted AM–GM splits the integral between the model's second moment
and an integrable power of the Japanese bracket. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d)

theorem integrable_floorWeight {θ : ℝ} (hθ : 0 < θ) (hu : θ < 2 / ((d:ℝ)+2)) :
    Integrable (floorWeight M θ) M.prior := by
  let r := 2 * (1-θ) / θ
  have hu' := (lt_div_iff₀ (by positivity : 0 < (d:ℝ)+2)).mp hu
  have hr : (Module.finrank ℝ (Point d) : ℝ) < r := by
    simp only [Point,finrank_euclideanSpace,Fintype.card_fin]
    exact (lt_div_iff₀ hθ).mpr (by linarith)
  have ht : 0 ≤ 1-θ := by nlinarith [show 0 ≤ (d:ℝ)*θ by positivity]
  have hi : Integrable (fun x => (1 + ‖x‖^2) * M.p x) volume := by
    simpa only [add_mul,one_mul,Pi.add_def] using M.integrable_priorDensity.add M.moment
  have hj : Integrable (fun x : Point d => (1 + ‖x‖^2) ^ (-r/2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hr
  change Integrable (floorWeight M θ) (volume.withDensity (fun x => ENNReal.ofReal (M.p x)))
  rw [integrable_withDensity_iff_integrable_smul' M.p_smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (M.p_pos _).le,smul_eq_mul]
  apply ((hi.const_mul (1-θ)).add (hj.const_mul θ)).mono'
    (M.p_smooth.continuous.measurable.mul (measurable_floorWeight M θ)).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have hx := M.p_pos x
  have hv : 0 < 1 + ‖x‖^2 := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted ht hθ.le (mul_pos hv hx).le
    (Real.rpow_nonneg hv.le (-r/2)) (by ring)
  rw [Real.mul_rpow hv.le hx.le,← Real.rpow_mul hv.le,
    show -r/2 * θ = -(1-θ) by unfold r; field_simp,
    mul_right_comm,← Real.rpow_add hv,add_neg_cancel,Real.rpow_zero,one_mul,
    Real.rpow_sub hx,Real.rpow_one] at h
  simpa only [Pi.mul_apply,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg
    (mul_pos hx (inv_pos.mpr (Real.rpow_pos_of_pos hx θ))).le,floorWeight,Real.rpow_neg hx.le,div_eq_mul_inv] using h

theorem floorWeight_pow (θ : ℝ) (q : ℕ) (x : Point d) :
    floorWeight M θ x ^ q = floorWeight M (q*θ) x := by
  unfold floorWeight
  rw [← Real.rpow_mul_natCast (M.p_pos x).le,neg_mul,mul_comm θ]

end ParticleReview
