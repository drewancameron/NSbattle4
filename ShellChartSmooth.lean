module

public import SurfaceJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Joint radial regularity in ordinary sphere charts (G2.4–5, G2.15–16) -/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology

namespace NestedSampling.Model
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem radial_local_inverse {F : Point d × ℝ → ℝ} {u : Point d × ℝ}
    {D : Point d × ℝ →L[ℝ] ℝ} (hF : ContDiffAt ℝ 1 F u) (hD : HasFDerivAt F D u)
    (e : ℝ ≃L[ℝ] ℝ) (he : (e : ℝ →L[ℝ] ℝ) = D ∘L .inr ℝ (Point d) ℝ) :
    ∃ I : (Point d × ℝ) → (Point d × ℝ), ContDiffAt ℝ 1 I (u.1, F u) ∧
      ∀ᶠ y in 𝓝 u, I (y.1, F y) = y := by
  let G := fun z : Point d × ℝ => (z.1, F z)
  let L := (ContinuousLinearMap.fst ℝ (Point d) ℝ).prod D
  have hk : L.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨z, r⟩ hz
    change (z, D (z, r)) = (0, 0) at hz
    obtain ⟨rfl, hr⟩ := Prod.mk.inj hz
    have hr' : e r = 0 := (DFunLike.congr_fun he r).trans hr
    have : r = 0 := e.injective (hr'.trans (map_zero e).symm)
    simp [this]
  have hs : L.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hk))
  let eG := ContinuousLinearEquiv.ofBijective L hk hs
  have hdG : HasFDerivAt G (eG : (Point d × ℝ) →L[ℝ] (Point d × ℝ)) u :=
    hasFDerivAt_fst.prodMk hD
  have hG : ContDiffAt ℝ 1 G u := contDiffAt_fst.prodMk hF
  exact ⟨hG.localInverse hdG (by decide), hG.to_localInverse hdG (by decide),
    (hG.hasStrictFDerivAt' hdG (by decide)).eventually_left_inverse⟩

/-- G2.4–5. Any C¹ variation of the direction and positive energy induces a C¹
radius. Invert the ambient map (direction, radius) ↦ (direction, energy)
locally, and identify its inverse on the sphere by continuity of the radius. -/
theorem contDiffAt_energyRadius_chart (M : Model d) {m : Point d} (hm : M.V m = 0)
    {c : E → sphere (0 : Point d) 1} {v : E → ℝ} {x : E}
    (hc : ContDiffAt ℝ 1 (fun y => (c y : Point d)) x)
    (hv : ContDiffAt ℝ 1 v x) (hp : 0 < v x) :
    ContDiffAt ℝ 1 (fun y => M.energyRadius m (c y) (v y)) x := by
  let R (y : E) := M.energyRadius m (c y) (v y)
  let u : Point d × ℝ := (c x, R x)
  let F := fun z : Point d × ℝ => M.V (m + z.2 • z.1)
  let G := fun z : Point d × ℝ => (z.1, F z)
  have hF3 : ContDiff ℝ 3 F := M.V_smooth.comp (by fun_prop)
  have hF : ContDiff ℝ 1 F := hF3.of_le (by decide)
  have hD := (hF.differentiable (by decide) u).hasFDerivAt
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 _ (M.energySlope_pos hm (c x) hp).ne')
  have h1 : HasFDerivAt (fun t : ℝ => F (c x,t)) (e : ℝ →L[ℝ] ℝ) (R x) :=
    (M.hasDerivAt_rayPotential m (c x) (R x)).hasFDerivAt_equiv
      (M.energySlope_pos hm (c x) hp).ne'
  have he : (e : ℝ →L[ℝ] ℝ) = fderiv ℝ F u ∘L .inr ℝ (Point d) ℝ := h1.unique (hD.comp (R x) (hasFDerivAt_prodMk_right (c x : Point d) (R x)))
  obtain ⟨I, hi, hlocal⟩ := radial_local_inverse hF.contDiffAt hD e he
  change ContDiffAt ℝ 1 I (G u) at hi
  have hgu : G u = ((c x : Point d), v x) :=
    Prod.ext rfl (M.rayPotential_energyRadius hm (c x) hp.le)
  rw [hgu] at hi
  have hh : ContDiffAt ℝ 1 (fun y => I ((c y : Point d), v y)) x :=
    hi.comp (f := fun y => ((c y : Point d), v y)) x (hc.prodMk hv)
  apply hh.snd.congr_of_eventuallyEq
  have hcc : ContinuousAt c x :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hc.continuousAt
  have hR : ContinuousAt R x :=
    (M.continuous_energyRadius hm).continuousAt.comp (f := fun y => (v y, c y)) (hv.continuousAt.prodMk hcc)
  have ht : Tendsto (fun y => ((c y : Point d), R y)) (𝓝 x) (𝓝 u) :=
    hc.continuousAt.prodMk hR
  filter_upwards [ht.eventually hlocal,
    hv.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
  have he : G ((c y : Point d), R y) = ((c y : Point d), v y) :=
    Prod.ext rfl (M.rayPotential_energyRadius hm (c y) (le_of_lt hy'))
  change I (G ((c y : Point d), R y)) = _ at hy
  rw [he] at hy
  exact congrArg Prod.snd hy.symm

/-- The shell parametrization is C¹ in any C¹ chart of the sphere, also
allowing energy to vary. Constant energy gives the chart in G2.15–16. -/
theorem contDiffAt_shellPoint_chart (M : Model d) {m : Point d} (hm : M.V m = 0)
    {c : E → sphere (0 : Point d) 1} {v : E → ℝ} {x : E}
    (hc : ContDiffAt ℝ 1 (fun y => (c y : Point d)) x)
    (hv : ContDiffAt ℝ 1 v x) (hp : 0 < v x) :
    ContDiffAt ℝ 1 (fun y => M.shellPoint m (v y) (c y)) x :=
  contDiffAt_const.add ((M.contDiffAt_energyRadius_chart hm hc hv hp).smul hc)

end NestedSampling.Model
