module

public import ParticleTimeEnergyMesh
public import ParticleTimeEnergyConvex
public import ParticleTimeEnergyCoercive
public import ParticleTimeEnergyShellBound

/-! # Unrestricted likelihood potentials with a convex prior energy

It suffices that the prior has an uphill density ratio bound for a
convex energy with sublevels of radius O(t^β), β < 1. The energy need
not be differentiable. All additional assumptions concern the prior.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {E : Point d → ℝ}

/-- Prior control for every potential in the original model. -/
theorem meshEnergy_convex (hm : Measurable E) (hcv : ConvexOn ℝ univ E)
    (z : Point d) (hz : E z = 0) {A β : ℝ} (hA : 0 < A) (hb : 0 < β) (hβ : β < 1)
    (hg : ∀ y : Point d, ‖y-z‖ ≤ A * (max 1 (E y))^β) (hp : MeshEnergyRatio M E) :
    MeshEnergy M E := by
  obtain ⟨C,hC,s,hs,h⟩ := time_energy_directions_convex M.dim hcv z hz hA hb hβ
    (fun y hy => by simpa only [max_eq_right hy] using hg y)
  exact meshEnergy_of_growth M hm hp
    (meshEnergyShell_of_exits M hcv hm hs hC (sub_pos.mpr hβ) h)
    (time_energy_coercive z hA hb hβ hg)

/-- A density proportional to exp(-E), with a superlinear power lower
bound for the convex energy, works for every likelihood potential. -/
theorem meshEnergy_log_concave (hcv : ConvexOn ℝ univ E)
    (z : Point d) (hz : E z = 0) {A β : ℝ} (hA : 0 < A) (hb : 0 < β) (hβ : β < 1)
    (hg : ∀ y : Point d, ‖y-z‖ ≤ A * (max 1 (E y))^β)
    {c : ℝ} (hc : 0 < c) (hp : ∀ y, M.p y = c * exp (-E y)) :
    MeshEnergy M E := by
  have hm : Measurable E := by
    have hf : E = fun y => log c - log (M.p y) := by
      ext y
      rw [hp,log_mul hc.ne' (exp_pos _).ne',log_exp]
      ring
    rw [hf]
    exact measurable_const.sub M.p_smooth.continuous.measurable.log
  exact meshEnergy_convex M hm hcv z hz hA hb hβ hg (meshEnergyRatio_of_density M E hc hp)

/-- A quadratic lower bound at the mode suffices. The density can
decay faster, at different rates in different directions. -/
theorem meshEnergy_quadratic_lower (hcv : ConvexOn ℝ univ E)
    (z : Point d) (hz : E z = 0) {a : ℝ} (ha : 0 < a)
    (hg : ∀ y : Point d, a * ‖y-z‖^2 ≤ E y)
    {c : ℝ} (hc : 0 < c) (hp : ∀ y, M.p y = c * exp (-E y)) :
    MeshEnergy M E := by
  refine meshEnergy_log_concave M hcv z hz (show 0 < √(a⁻¹) by positivity)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num) ?_ hc hp
  intro y
  rw [← sqrt_eq_rpow]
  have h : 0 ≤ max 1 (E y) := zero_le_one.trans (le_max_left ..)
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt h,inv_mul_eq_div]
  exact (le_div_iff₀' ha).mpr ((hg y).trans (le_max_right ..))

end ParticleReview.Shrinking
