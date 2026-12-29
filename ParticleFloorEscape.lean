module

public import ParticleAdaptiveGaussian
public import ParticleScaleGeometry
import Mathlib.Probability.Distributions.Gaussian.Fernique
import RefreshRegularity

/-! # Shrinking the distance to the minimum under an arbitrary Gaussian proposal

Projection onto the displacement from the mode reduces the estimate to
a real Gaussian. Its density at distance D/2 is at most 2/D because it
is nonincreasing on the positive half-line and integrates to one. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling Set Metric Real
open scoped RealInnerProductSpace Topology ENNReal NNReal
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private theorem gaussian_interval (v : ℝ≥0) {D t : ℝ} (hD : 0 < D)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    (gaussianReal 0 v).real (Icc (-D-t*D) (-D+t*D)) ≤ 4*t := by
  have hneg : -D+t*D ≤ -(D/2) := by nlinarith
  by_cases hv : v = 0
  · have hn : (0:ℝ) ∉ Icc (-D-t*D) (-D+t*D) := fun h => by linarith [h.2]
    simp [hv,measureReal_def,Measure.dirac_apply',hn,ht]
  let f := gaussianPDFReal 0 v
  have hmono {x y : ℝ} (hx : |x| ≤ |y|) : f y ≤ f x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,sq_abs] at h
    simp only [f,gaussianPDFReal,sub_zero]
    gcongr
  have hi := integrable_gaussianPDFReal 0 v
  have hh : f (D/2) * (D/2) ≤ 1 := by
    have h := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Icc
      (measure_Icc_lt_top (a := (0:ℝ)) (b := D/2)).ne
      (f := f) (c := f (D/2)) (fun x hx => hmono (by
        rw [abs_of_nonneg hx.1,abs_of_pos (half_pos hD)]; exact hx.2)) hi.integrableOn
    rw [Real.volume_real_Icc,sub_zero,max_eq_left (half_pos hD).le] at h
    exact h.trans ((setIntegral_le_integral hi (ae_of_all _ fun x =>
      gaussianPDFReal_nonneg ..)).trans_eq (integral_gaussianPDFReal_eq_one _ hv))
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]
  have hc : IntegrableOn (fun _ => f (D/2)) (Icc (-D-t*D) (-D+t*D)) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have h := setIntegral_mono_on hi.integrableOn hc measurableSet_Icc
    (fun x hx => hmono (by rw [abs_of_pos (half_pos hD)]; linarith [hx.2,neg_le_abs x]))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by nlinarith)] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hh ht])

/-- Uniform over all covariance matrices, including degenerate projected laws. -/
theorem gaussian_shrink (B : Matrix (Fin d) (Fin d) ℝ) {x m : Point d} (hx : 0 < ‖x-m‖)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    (multivariateGaussian 0 B).real {z : Point d | ‖x+z-m‖ ≤ t*‖x-m‖} ≤ 4*t := by
  let Q := multivariateGaussian (0 : Point d) B
  let L := innerSL ℝ (x-m)
  let D := ‖x-m‖^2
  let U := Icc (-D-t*D) (-D+t*D)
  have h₁ : (Q.map L).real U ≤ 4*t := by
    rw [IsGaussian.map_eq_gaussianReal,L.integral_comp_id_comm IsGaussian.integrable_id]
    unfold Q
    rw [integral_id_multivariateGaussian,map_zero]
    exact gaussian_interval _ (by unfold D; positivity) ht ht'
  rw [map_measureReal_apply L.continuous.measurable measurableSet_Icc] at h₁
  refine le_trans (measureReal_mono ?_) h₁
  intro z hz
  have h := (abs_real_inner_le_norm (x-m) (x+z-m)).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [add_sub_right_comm,inner_add_right,real_inner_self_eq_norm_sq,abs_le] at h
  change ⟪x-m,z⟫ ∈ Icc (-‖x-m‖^2-t*‖x-m‖^2) (-‖x-m‖^2+t*‖x-m‖^2)
  constructor <;> linarith [h.1,h.2]

/-- One attempt cannot gain an arbitrarily large amount of log mass
without paying an exponential probability, regardless of the selected fit. -/
theorem gaussian_mass_escape :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, C ≤ s → ∀ u : ℝ, 0 ≤ u →
    ∀ (B : Matrix (Fin d) (Fin d) ℝ) (x : Point d), r s ≤ M.mass x →
      (multivariateGaussian 0 B).real {z | M.mass (x+z) < r (s+d*(C+u))} ≤ exp (-u) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  obtain ⟨a,A,ha,hA,h⟩ := scaleBalls M hm
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 h
  let C := max 1 (max s₀ (log (4*A/a)))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hA' : 4*A/a ≤ exp C := (log_le_iff_le_exp (by positivity)).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  refine ⟨C,hC,fun s hs u hu B x hx => ?_⟩
  have hs' : s₀ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hl : a * exp (-s/d) ≤ ‖x-m‖ := by
    by_contra! hlt
    exact hx.not_gt ((hs₀ s hs').1 (mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)))
  have hx' : 0 < ‖x-m‖ := lt_of_lt_of_le (by positivity) hl
  have ht : exp (-u)/4 ≤ 1/2 := by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  refine le_trans (measureReal_mono ?_) ((gaussian_shrink B hx' (by positivity) ht).trans_eq
    (by ring))
  intro z hz
  have hdist := mem_closedBall.mp
    ((hs₀ (s+d*(C+u)) (hs'.trans (le_add_of_nonneg_right (by positivity)))).2 hz)
  rw [dist_eq_norm] at hdist
  apply hdist.trans
  rw [show -(s+d*(C+u))/(d:ℝ) = -s/d + -u - C by field_simp; ring,exp_sub,exp_add]
  rw [div_le_iff₀ ha] at hA'
  calc
    _ = (exp (-u)/4 * exp (-s/d)) * (4*A) / exp C := by ring
    _ ≤ (exp (-u)/4 * exp (-s/d)) * (exp C * a) / exp C := by gcongr
    _ = exp (-u)/4 * (a * exp (-s/d)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
end ParticleReview
