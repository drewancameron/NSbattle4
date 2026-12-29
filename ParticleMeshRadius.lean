module

public import RadialInverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Energy radius at the mesh scale near the peak

Fix a minimum `m` of the potential and a direction `w`. The second radial
derivative `Q(w) = D²V(m)[w,w]` is bounded below by the Hessian constant.
Along the ray, `V(m + t w) / t² → Q(w)/2` as `t ↓ 0`, by two applications of
l'Hôpital's rule using only differentiability of `DV` at `m`. Inverting on
a unit ray gives `energyRadius m w (2 r²) / r → 2 / √Q(w)` as `r ↓ 0`.
The limits are pointwise in the direction. No rate is claimed.
-/

@[expose] public section
noncomputable section
open Set Metric Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-! ## Step 1. Bounds on the second radial derivative -/

/-- The Hessian constant bounds the quadratic form from below at every point. -/
theorem meshForm_lower (M : Model d) (m w : Point d) :
    M.hessianLowerBound * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ M.V) m w w := by
  unfold Model.hessianLowerBound
  exact M.hessian.choose_spec.2 m w

/-- The operator norm bounds the quadratic form from above. -/
theorem meshForm_upper (M : Model d) (m w : Point d) :
    fderiv ℝ (fderiv ℝ M.V) m w w ≤ ‖fderiv ℝ (fderiv ℝ M.V) m‖ * ‖w‖ ^ 2 := by
  calc fderiv ℝ (fderiv ℝ M.V) m w w
      ≤ ‖fderiv ℝ (fderiv ℝ M.V) m w w‖ := (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ (fderiv ℝ M.V) m w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ M.V) m‖ * ‖w‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- On a unit direction the quadratic form is strictly positive. -/
theorem meshForm_pos (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1) :
    0 < fderiv ℝ (fderiv ℝ M.V) m w w := by
  have h := meshForm_lower M m (w : Point d)
  rw [norm_eq_of_mem_sphere w, one_pow, mul_one] at h
  exact M.hessianLowerBound_pos.trans_le h

/-- The quadratic form is continuous in the direction. -/
theorem continuous_meshForm (M : Model d) (m : Point d) :
    Continuous fun w : Point d => fderiv ℝ (fderiv ℝ M.V) m w w :=
  Continuous.clm_apply (f := fun w : Point d => fderiv ℝ (fderiv ℝ M.V) m w)
    (g := fun w : Point d => w) (fderiv ℝ (fderiv ℝ M.V) m).continuous continuous_id

/-! ## Step 2. Second-order behaviour on one ray -/

private theorem hasDerivAt_meshSlope (M : Model d) (m w : Point d) (r : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ M.V (m + s • w) w)
      ((fderiv ℝ (fderiv ℝ M.V) (m + r • w) w) w) r := by
  have hline : HasDerivAt (fun s : ℝ => m + s • w) w r := by
    simpa using ((hasDerivAt_id' r).smul_const w).const_add m
  have hDV := (M.V_smooth.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  simpa [Function.comp_def] using ((hDV _).hasFDerivAt.comp_hasDerivAt r hline).clm_apply
    (hasDerivAt_const r w)

/-- The radial slope divided by the radius tends to the quadratic form. -/
theorem meshSlope_ratio (M : Model d) {m : Point d} (hm : M.V m = 0) (w : Point d) :
    Tendsto (fun t : ℝ => fderiv ℝ M.V (m + t • w) w / t) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ M.V) m w w)) := by
  have h := hasDerivAt_meshSlope M m w 0
  simp only [zero_smul, add_zero] at h
  refine (hasDerivAt_iff_tendsto_slope.mp h).congr fun t => ?_
  simp [slope_def_field, M.fderiv_potential_eq_zero_at_min hm]

/-- The energy on a ray divided by the squared radius tends to half the quadratic form.
The direction need not be a unit vector. -/
theorem meshRay_ratio (M : Model d) {m : Point d} (hm : M.V m = 0) (w : Point d) :
    Tendsto (fun t : ℝ => M.rayPotential m w t / t ^ 2) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ M.V) m w w / 2)) := by
  have hhalf : Tendsto (fun t : ℝ => fderiv ℝ M.V (m + t • w) w / (2 * t)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ M.V) m w w / 2)) := by
    refine (((meshSlope_ratio M hm w).mono_left
      (nhdsWithin_mono _ fun t ht => (mem_Ioi.mp ht).ne')).div_const 2).congr fun t => ?_
    ring
  refine HasDerivAt.lhopital_zero_nhdsGT (f := M.rayPotential m w) (g := fun t : ℝ => t ^ 2)
    (f' := fun t : ℝ => fderiv ℝ M.V (m + t • w) w) (g' := fun t : ℝ => 2 * t)
    ?_ ?_ ?_ ?_ ?_ hhalf
  · exact Eventually.of_forall fun t => M.hasDerivAt_rayPotential m w t
  · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
  · exact eventually_nhdsWithin_of_forall fun t ht => (mul_pos two_pos (mem_Ioi.mp ht)).ne'
  · have hc := (M.hasDerivAt_rayPotential m w 0).continuousAt.tendsto
    have h0 : M.rayPotential m w 0 = 0 := by simp [Model.rayPotential, hm]
    rw [h0] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · have h : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds

/-- Two-sided quadratic bounds for the potential on a short initial segment of a ray. -/
theorem meshRay_second_order (M : Model d) {m : Point d} (hm : M.V m = 0) (w : Point d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) η,
      (fderiv ℝ (fderiv ℝ M.V) m w w - ε) * t ^ 2 / 2 ≤ M.V (m + t • w) ∧
      M.V (m + t • w) ≤ (fderiv ℝ (fderiv ℝ M.V) m w w + ε) * t ^ 2 / 2 := by
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp (meshRay_ratio M hm w) (ε / 2) (half_pos hε)))
  refine ⟨η / 2, half_pos hη, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    simp [hm]
  · have hd : |M.rayPotential m w t / t ^ 2 - fderiv ℝ (fderiv ℝ M.V) m w w / 2| < ε / 2 := by
      have h := hb (y := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
        linarith [ht.2]) (mem_Ioi.mpr hpos)
      rwa [Real.dist_eq] at h
    rw [abs_lt] at hd
    have ht2 : 0 < t ^ 2 := pow_pos hpos 2
    have hV : M.V (m + t • w) = M.rayPotential m w t / t ^ 2 * t ^ 2 := by
      have hray : M.rayPotential m w t = M.V (m + t • w) := rfl
      rw [hray]
      exact (div_mul_cancel₀ _ ht2.ne').symm
    have h1 := mul_pos (show 0 < M.rayPotential m w t / t ^ 2 -
      fderiv ℝ (fderiv ℝ M.V) m w w / 2 + ε / 2 by linarith [hd.1]) ht2
    have h2 := mul_pos (show 0 < fderiv ℝ (fderiv ℝ M.V) m w w / 2 + ε / 2 -
      M.rayPotential m w t / t ^ 2 by linarith [hd.2]) ht2
    rw [hV]
    constructor <;> nlinarith [h1, h2]

/-! ## Step 3. Radius asymptotics -/

theorem meshRadius_zero (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) : M.energyRadius m w 0 = 0 := by
  have h := M.energyRadius_rayPotential hm w (le_refl (0 : ℝ))
  simpa [Model.rayPotential, hm] using h

/-- The radius at energy `2 r²` tends to zero through positive values. -/
theorem meshRadius_tendsto (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) :
    Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hRc : Continuous fun r : ℝ => M.energyRadius m w (2 * r ^ 2) :=
    (M.continuous_energyRadius hm).comp
      ((by fun_prop : Continuous fun r : ℝ => 2 * r ^ 2).prodMk continuous_const)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2)) (𝓝 0) (𝓝 0) := by
      have h := hRc.tendsto 0
      simpa [meshRadius_zero M hm w] using h
    exact h.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun r hr =>
      M.energyRadius_pos hm w (mul_pos two_pos (pow_pos (mem_Ioi.mp hr) 2))

/-- The radius of the energy shell `V = 2 r²` in direction `w`, divided by `r`, tends to
`2 / √(D²V(m)[w,w])` as `r ↓ 0`. -/
theorem meshRadius_limit (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : Metric.sphere (0 : Point d) 1) :
    Tendsto (fun r : ℝ => M.energyRadius m w (2 * r ^ 2) / r) (𝓝[>] 0)
      (𝓝 (2 / Real.sqrt (fderiv ℝ (fderiv ℝ M.V) m w w))) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = fderiv ℝ (fderiv ℝ M.V) m w w := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQdef]; exact meshForm_pos M m w
  have hratio : Tendsto (fun t : ℝ => M.rayPotential m w t / t ^ 2) (𝓝[>] 0) (𝓝 (Q / 2)) := by
    rw [hQdef]; exact meshRay_ratio M hm (w : Point d)
  rw [← hQdef]
  have hcomp := hratio.comp (meshRadius_tendsto M hm w)
  have hsq : Tendsto (fun r : ℝ => (M.energyRadius m w (2 * r ^ 2) / r) ^ 2) (𝓝[>] 0)
      (𝓝 (4 / Q)) := by
    have hinv := (hcomp.inv₀ (div_pos hQ two_pos).ne').const_mul 2
    have hval : 2 * (Q / 2)⁻¹ = 4 / Q := by ring
    rw [hval] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : (0 : ℝ) < r := hr
    have hr0' : r ≠ 0 := hr0.ne'
    have hR0 : M.energyRadius m w (2 * r ^ 2) ≠ 0 :=
      (M.energyRadius_pos hm w (mul_pos two_pos (pow_pos hr0 2))).ne'
    simp only [Function.comp_apply]
    rw [M.rayPotential_energyRadius hm w (mul_pos two_pos (pow_pos hr0 2)).le]
    field_simp
  have hsqrt := (Real.continuous_sqrt.tendsto (4 / Q)).comp hsq
  have hval2 : Real.sqrt (4 / Q) = 2 / Real.sqrt Q := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hval2] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : (0 : ℝ) < r := hr
  have hRpos := M.energyRadius_pos hm w (mul_pos two_pos (pow_pos hr0 2))
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (div_pos hRpos hr0).le

end ParticleReview.Shrinking
