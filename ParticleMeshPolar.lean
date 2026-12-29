module

public import MassRegularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Polar limit of the prior sublevel mass at the potential minimum

Given the radius asymptotic on every unit ray, the prior mass of the
sublevel at energy `2 r ^ 2` divided by `r ^ d` converges to an explicit
positive angular integral. Dominated convergence on the sphere uses the
global Hessian lower bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Second derivative of the potential at `m` along one direction. -/
def meshPolarForm (m w : Point d) : ℝ := fderiv ℝ (fderiv ℝ M.V) m w w

/-- Prior density at `m` times the volume of the ellipsoid where the
second derivative form is at most four, written in polar coordinates. -/
def meshPolarMass (m : Point d) : ℝ :=
  M.p m / d * ∫ w : sphere (0 : Point d) 1, (2 / √(meshPolarForm M m w)) ^ d
    ∂(volume : Measure (Point d)).toSphere

theorem meshPolarForm_pos (m : Point d) (w : sphere (0 : Point d) 1) :
    0 < meshPolarForm M m w := by
  have h := M.hessian.choose_spec.2 m (w : Point d)
  rw [norm_eq_of_mem_sphere w, one_pow, mul_one] at h
  exact M.hessian.choose_spec.1.trans_le h

theorem continuous_meshPolarForm (m : Point d) :
    Continuous (fun w : sphere (0 : Point d) 1 => meshPolarForm M m w) :=
  ((fderiv ℝ (fderiv ℝ M.V) m).continuous.comp continuous_subtype_val).clm_apply
    continuous_subtype_val

theorem meshPolarMass_pos (m : Point d) : 0 < meshPolarMass M m := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hpos (w : sphere (0 : Point d) 1) : 0 < (2 / √(meshPolarForm M m w)) ^ d :=
    pow_pos (div_pos two_pos (Real.sqrt_pos.mpr (meshPolarForm_pos M m w))) d
  have hcont : Continuous (fun w : sphere (0 : Point d) 1 => (2 / √(meshPolarForm M m w)) ^ d) :=
    (continuous_const.div (Real.continuous_sqrt.comp (continuous_meshPolarForm M m))
      (fun w => (Real.sqrt_pos.mpr (meshPolarForm_pos M m w)).ne')).pow d
  have hsupp : Function.support
      (fun w : sphere (0 : Point d) 1 => (2 / √(meshPolarForm M m w)) ^ d) = univ :=
    eq_univ_of_forall fun w => (hpos w).ne'
  refine mul_pos (div_pos (M.p_pos m) hd) ?_
  rw [integral_pos_iff_support_of_nonneg (fun w => (hpos w).le)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hsupp]
  exact pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp volume.toSphere_ne_zero)

/-- The weighted mean of the prior density on a short ray segment
tends to the density at the base point divided by the dimension. -/
theorem meshRadialMean (m w : Point d) :
    Tendsto (fun R : ℝ => (∫ ρ in (0:ℝ)..R, ρ ^ (d - 1) * M.p (m + ρ • w)) / R ^ d)
      (𝓝[>] 0) (𝓝 (M.p m / d)) := by
  have hd : 1 ≤ d := le_trans (by decide) M.dim
  have hcast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  let g : ℝ → ℝ := fun ρ => ρ ^ (d - 1) * M.p (m + ρ • w)
  let G : ℝ → ℝ := fun R => ∫ u in (0:ℝ)..1, u ^ (d - 1) * M.p (m + (R * u) • w)
  have hG : Continuous G := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (R : ℝ) (u : ℝ) => u ^ (d - 1) * M.p (m + (R * u) • w)) _
      (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
    exact (continuous_snd.pow _).mul (M.p_smooth.continuous.comp (by fun_prop))
  have hG0 : G 0 = M.p m / d := by
    change (∫ u in (0:ℝ)..1, u ^ (d - 1) * M.p (m + ((0:ℝ) * u) • w)) = M.p m / d
    simp only [zero_mul, zero_smul, add_zero]
    rw [intervalIntegral.integral_mul_const, integral_pow, hcast]
    simp
    ring
  have key : ∀ R : ℝ, 0 < R → (∫ ρ in (0:ℝ)..R, g ρ) / R ^ d = G R := by
    intro R hR
    have h1 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) g hR.ne'
    have h2 : (∫ x in (0:ℝ)..1, g (R * x)) = R ^ (d - 1) * G R := by
      change (∫ x in (0:ℝ)..1, g (R * x)) =
        R ^ (d - 1) * ∫ u in (0:ℝ)..1, u ^ (d - 1) * M.p (m + (R * u) • w)
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      change (R * u) ^ (d - 1) * M.p (m + (R * u) • w) =
        R ^ (d - 1) * (u ^ (d - 1) * M.p (m + (R * u) • w))
      rw [mul_pow, mul_assoc]
    rw [h2, mul_zero, mul_one, smul_eq_mul] at h1
    have hI : (∫ ρ in (0:ℝ)..R, g ρ) = R * (R ^ (d - 1) * G R) := by
      rw [h1, mul_inv_cancel_left₀ hR.ne']
    have hRd : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [div_eq_iff (pow_pos hR d).ne', hI, hRd]
    ring
  have ht : Tendsto G (𝓝[>] 0) (𝓝 (M.p m / d)) := by
    rw [← hG0]
    exact (hG.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (key R hR).symm

/-- A radius asymptotic on one ray gives the limit of the radial prior
primitive on the scale `r ^ d`. -/
theorem meshRadialPrimitive_ratio {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {l : ℝ}
    (hr : Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2) / r) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun r : ℝ => M.radialPriorPrimitive m w (2 * r ^ 2) / r ^ d) (𝓝[>] 0)
      (𝓝 (M.p m / d * l ^ d)) := by
  have hpos : ∀ r : ℝ, 0 < r → 0 < M.energyRadius m w (2 * r ^ 2) := fun r hr0 =>
    M.energyRadius_pos hm w (by positivity)
  have hR0 : Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := hr.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr0
    have hr0' : (0:ℝ) < r := hr0
    exact div_mul_cancel₀ _ hr0'.ne'
  have hR' : Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hR0, by
      filter_upwards [self_mem_nhdsWithin] with r hr0
      exact hpos r hr0⟩
  refine (((meshRadialMean M m (w : Point d)).comp hR').mul (hr.pow d)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr0' : (0:ℝ) < r := hr0
  have hRp := hpos r hr0'
  change M.radialPriorPrimitive m w (2 * r ^ 2) / M.energyRadius m w (2 * r ^ 2) ^ d *
    (M.energyRadius m w (2 * r ^ 2) / r) ^ d = M.radialPriorPrimitive m w (2 * r ^ 2) / r ^ d
  generalize M.radialPriorPrimitive m w (2 * r ^ 2) = a
  generalize M.energyRadius m w (2 * r ^ 2) = R at hRp
  rw [div_pow]
  field_simp

/-- The global Hessian bound confines the energy radius linearly. -/
theorem meshEnergyRadius_le {m : Point d} (hm : M.V m = 0) (w : sphere (0 : Point d) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    M.energyRadius m w (2 * r ^ 2) ≤ (4 / M.hessianLowerBound + 1) * r := by
  have hc := M.hessianLowerBound_pos
  have hR0 := M.energyRadius_nonneg m w (2 * r ^ 2)
  have hV : M.V (m + M.energyRadius m w (2 * r ^ 2) • (w : Point d)) = 2 * r ^ 2 :=
    M.rayPotential_energyRadius hm w (by positivity)
  have hq := M.potential_quadratic_lowerBound hm
    (m + M.energyRadius m w (2 * r ^ 2) • (w : Point d))
  rw [hV, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere w, mul_one,
    Real.norm_of_nonneg hR0] at hq
  generalize M.energyRadius m w (2 * r ^ 2) = R at hR0 hq
  generalize M.hessianLowerBound = c at hc hq
  have ha : 0 < 4 / c := by positivity
  have hca : c * (4 / c) = 4 := by field_simp
  generalize 4 / c = a at ha hca
  have h1 : R ^ 2 ≤ a * r ^ 2 := by
    have h : c * R ^ 2 ≤ c * (a * r ^ 2) :=
      calc c * R ^ 2 = 2 * (c / 2 * R ^ 2) := by ring
        _ ≤ 2 * (2 * r ^ 2) := by linarith
        _ = c * a * r ^ 2 := by rw [hca]; ring
        _ = c * (a * r ^ 2) := by ring
    exact le_of_mul_le_mul_left h hc
  by_contra h
  rw [not_le] at h
  have h0 : 0 ≤ (a + 1) * r := by positivity
  have h2 : ((a + 1) * r) ^ 2 < R ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt h0 h),
      mul_nonneg h0 (sub_nonneg.mpr h.le)]
  have h3 : a * r ^ 2 ≤ ((a + 1) * r) ^ 2 := by
    nlinarith [sq_nonneg r, mul_nonneg ha.le (sq_nonneg r),
      mul_nonneg (sq_nonneg a) (sq_nonneg r)]
  linarith

/-- One constant dominates the rescaled radial primitive over all
directions and all small radii. -/
theorem meshRadialPrimitive_bound {m : Point d} (hm : M.V m = 0) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ w : sphere (0 : Point d) 1,
      ‖M.radialPriorPrimitive m w (2 * r ^ 2) / r ^ d‖ ≤ C := by
  have hd : 1 ≤ d := le_trans (by decide) M.dim
  have hK0 : 0 < 4 / M.hessianLowerBound + 1 := by
    have := M.hessianLowerBound_pos
    positivity
  have hle := fun (w : sphere (0 : Point d) 1) (r : ℝ) (hr : 0 ≤ r) =>
    meshEnergyRadius_le M hm w hr
  generalize 4 / M.hessianLowerBound + 1 = K at hK0 hle
  obtain ⟨P, hP⟩ := (isCompact_closedBall m K).bddAbove_image
    M.p_smooth.continuous.continuousOn
  have hP0 : 0 ≤ P :=
    (M.p_pos m).le.trans (hP (mem_image_of_mem _ (mem_closedBall_self hK0.le)))
  refine ⟨P * K ^ d, fun r hr hr1 w => ?_⟩
  have hR0 := M.energyRadius_nonneg m w (2 * r ^ 2)
  have hRK := hle w r hr.le
  have hprim : M.radialPriorPrimitive m w (2 * r ^ 2) =
      ∫ ρ in (0:ℝ)..M.energyRadius m w (2 * r ^ 2), ρ ^ (d - 1) * M.p (m + ρ • (w : Point d)) :=
    rfl
  rw [hprim]
  generalize M.energyRadius m w (2 * r ^ 2) = R at hR0 hRK
  have hint : ‖∫ ρ in (0:ℝ)..R, ρ ^ (d - 1) * M.p (m + ρ • (w : Point d))‖ ≤
      R ^ (d - 1) * P * |R - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hR0] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hp : M.p (m + x • (w : Point d)) ≤ P := hP (mem_image_of_mem _ (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere w, mul_one, Real.norm_of_nonneg hx0]
      exact hx.2.trans (hRK.trans (mul_le_of_le_one_right hK0.le hr1))))
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx0, Real.norm_of_nonneg (M.p_pos _).le]
    exact mul_le_mul (pow_le_pow_left₀ hx0 hx.2 _) hp (M.p_pos _).le (pow_nonneg hR0 _)
  rw [sub_zero, abs_of_nonneg hR0] at hint
  have hRd : R ^ d = R ^ (d - 1) * R := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [norm_div, norm_pow, Real.norm_of_nonneg hr.le, div_le_iff₀ (pow_pos hr d)]
  calc ‖∫ ρ in (0:ℝ)..R, ρ ^ (d - 1) * M.p (m + ρ • (w : Point d))‖
      ≤ R ^ (d - 1) * P * R := hint
    _ = P * R ^ d := by rw [hRd]; ring
    _ ≤ P * (K * r) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRK d) hP0
    _ = P * K ^ d * r ^ d := by rw [mul_pow]; ring

/-- The explicit limit: the sublevel mass at energy `2 r ^ 2` divided by
`r ^ d` tends to `meshPolarMass`. -/
theorem meshPolar_tendsto {m : Point d} (hm : M.V m = 0)
    (hr : ∀ w : Metric.sphere (0 : Point d) 1,
      Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2) / r) (𝓝[>] 0)
        (𝓝 (2 / Real.sqrt (fderiv ℝ (fderiv ℝ M.V) m w w)))) :
    Tendsto (fun r : ℝ => M.sublevelCDF (2 * r ^ 2) / r ^ d) (𝓝[>] 0)
      (𝓝 (meshPolarMass M m)) := by
  obtain ⟨C, hC⟩ := meshRadialPrimitive_bound M hm
  have hlim : Tendsto (fun r : ℝ => ∫ w : sphere (0 : Point d) 1,
      M.radialPriorPrimitive m w (2 * r ^ 2) / r ^ d ∂(volume : Measure (Point d)).toSphere)
      (𝓝[>] 0) (𝓝 (∫ w : sphere (0 : Point d) 1,
        M.p m / d * (2 / √(meshPolarForm M m w)) ^ d ∂(volume : Measure (Point d)).toSphere)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact Eventually.of_forall fun r => (((M.continuous_radialPriorPrimitive hm).comp
        (f := fun w : sphere (0 : Point d) 1 => (2 * r ^ 2, w))
        (continuous_const.prodMk continuous_id)).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr0 hr1
      exact ae_of_all _ (hC r hr0 hr1)
    · exact integrable_const C
    · exact ae_of_all _ fun w => meshRadialPrimitive_ratio M hm w (hr w)
  rw [meshPolarMass, ← integral_const_mul]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr0' : (0:ℝ) < r := hr0
  rw [M.sublevelCDF_eq_sphere_integral m hm (by positivity : (0:ℝ) < 2 * r ^ 2)]
  exact integral_div _ _

/-- Polar limit of the sublevel mass at the peak, with a positive constant. -/
theorem meshPolar_limit (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hr : ∀ w : Metric.sphere (0 : Point d) 1,
      Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2) / r) (𝓝[>] 0)
        (𝓝 (2 / Real.sqrt (fderiv ℝ (fderiv ℝ M.V) m w w)))) :
    ∃ B : ℝ, 0 < B ∧
      Tendsto (fun r : ℝ => M.sublevelCDF (2 * r ^ 2) / r ^ d) (𝓝[>] 0) (𝓝 B) :=
  ⟨meshPolarMass M m, meshPolarMass_pos M m, meshPolar_tendsto M hm hr⟩

end ParticleReview.Shrinking
