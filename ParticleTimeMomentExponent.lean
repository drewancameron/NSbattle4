module

public import ParticleMeshTaylor

/-! # Sublinear growth of the mesh Laplace exponent

After division by the Laplace parameter the loss at a fixed time
tends to zero. The weighted scale in the first moment identity
dominates the integrand, even on the infinite time interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

theorem meshExponent_sublinear_real :
    Tendsto (fun u : ℝ => meshExponent M x u / u) atTop (𝓝 0) := by
  let w := fun s => exp s * (1 - rareHolding M s x)
  let F := fun u s => meshScale M x s / (1 + u * meshScale M x s)
  have hs := meshExponent_scale_measurable M x
  have hw : Measurable w :=
    Real.measurable_exp.mul (measurable_const.sub (measurable_rareHolding M).of_uncurry_right)
  have hlim (s : ℝ) : Tendsto (fun u => F u s) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const
      (meshExponent_scale_pos M x s))).const_div_atTop _
  have hi : Tendsto (fun u => ∫ s in Ioi (0:ℝ), w s * F u s) atTop
      (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => w s * meshScale M x s)
    · exact Eventually.of_forall fun u =>
        (hw.mul (hs.div (measurable_const.add (hs.const_mul u)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
      refine ae_of_all _ fun s => ?_
      have hp := meshExponent_scale_pos M x s
      have hw' : 0 ≤ w s :=
        mul_nonneg (exp_pos s).le (sub_nonneg.mpr (rareHolding_mem_Icc M s x).2)
      unfold F
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (div_le_self hp.le (le_add_of_nonneg_right (mul_nonneg hu hp.le))) hw'
    · exact meshExponent_weight_integrable M x hs zero_le_one fun s _ => by
        rw [abs_of_pos (meshExponent_scale_pos M x s),one_mul]
    · exact ae_of_all _ fun s => by simpa only [mul_zero] using (hlim s).const_mul (w s)
  rw [integral_zero] at hi
  have h := (hlim 0).add hi
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have he (s : ℝ) : F u s = meshLoss M x u s / u := by
    unfold F meshLoss
    field_simp
  rw [meshExponent,add_div,← integral_div,he]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun s =>
    (congrArg (w s * ·) (he s)).trans (mul_div_assoc _ _ _).symm)

/-- Integer Laplace parameters suffice for the strict-cut argument
that rules out any finite upper bound on the limiting rank moment. -/
theorem meshExponent_sublinear :
    Tendsto (fun k : ℕ => meshExponent M x (k:ℝ) / (k:ℝ)) atTop (𝓝 0) :=
  (meshExponent_sublinear_real M x).comp tendsto_natCast_atTop_atTop

end ParticleReview.Shrinking
