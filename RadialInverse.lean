module

public import PotentialRays
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # Inverting the potential along unit rays -/

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology

namespace NestedSampling.Model
variable {d : ℕ}

/-- Radius of the point on direction `w` with the prescribed energy, measured from a
minimum `m`. Negative energies use the zero-energy radius. -/
def energyRadius (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1) (v : ℝ) : ℝ :=
  (Function.invFun (fun r : Ici (0 : ℝ) => M.rayPotential m w r) (max v 0) : Ici (0 : ℝ))

theorem energyRadius_nonneg (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1) (v : ℝ) :
    0 ≤ M.energyRadius m w v :=
  (Function.invFun (fun r : Ici (0 : ℝ) => M.rayPotential m w r) (max v 0)).property

private theorem rayPotential_energyRadius_max (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) (v : ℝ) :
    M.rayPotential m w (M.energyRadius m w v) = max v 0 := by
  obtain ⟨r, ⟨hr, hv⟩, _⟩ := M.existsUnique_rayPotential_eq hm (norm_eq_of_mem_sphere w) (le_max_right v 0)
  exact Function.invFun_eq (f := fun r : Ici (0 : ℝ) => M.rayPotential m w r) ⟨⟨r, hr⟩, hv⟩

theorem rayPotential_energyRadius (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {v : ℝ} (hv : 0 ≤ v) :
    M.rayPotential m w (M.energyRadius m w v) = v := by
  simpa [max_eq_left hv] using M.rayPotential_energyRadius_max hm w v

theorem rayPotential_le_iff_le_energyRadius (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) :
    M.rayPotential m w r ≤ v ↔ r ≤ M.energyRadius m w v := by
  conv_lhs => rw [← M.rayPotential_energyRadius hm w hv]
  exact (M.strictMonoOn_rayPotential hm (norm_eq_of_mem_sphere w)).le_iff_le hr (M.energyRadius_nonneg ..)

theorem energyRadius_rayPotential (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {r : ℝ} (hr : 0 ≤ r) :
    M.energyRadius m w (M.rayPotential m w r) = r :=
  ((M.strictMonoOn_rayPotential hm (norm_eq_of_mem_sphere w)).eq_iff_eq
    (M.energyRadius_nonneg ..) hr).mp (M.rayPotential_energyRadius hm w (M.V_nonneg _))

theorem energyRadius_pos (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {v : ℝ} (hv : 0 < v) : 0 < M.energyRadius m w v := by
  apply lt_of_le_of_ne (M.energyRadius_nonneg ..)
  intro h
  exact hv.ne (by simpa [← h, rayPotential, hm] using M.rayPotential_energyRadius hm w hv.le)

/-- The inverse radius varies continuously in energy and direction, including at zero. -/
theorem continuous_energyRadius (M : Model d) {m : Point d} (hm : M.V m = 0) :
    Continuous (fun p : ℝ × sphere (0 : Point d) 1 => M.energyRadius m p.2 p.1) := by
  have hV (r : ℝ) : Continuous (fun p : ℝ × sphere (0 : Point d) 1 => M.rayPotential m p.2 r) :=
    M.V_smooth.continuous.comp (by fun_prop)
  have hE : Continuous (fun p : ℝ × sphere (0 : Point d) 1 => max p.1 0) :=
    continuous_fst.max continuous_const
  have hcompare (p : ℝ × sphere (0 : Point d) 1) {r : ℝ} (hr : 0 ≤ r) :
      (M.rayPotential m p.2 r < max p.1 0 ↔ r < M.energyRadius m p.2 p.1) ∧
      (max p.1 0 < M.rayPotential m p.2 r ↔ M.energyRadius m p.2 p.1 < r) := by
    rw [← M.rayPotential_energyRadius_max hm p.2 p.1]
    have hs := M.strictMonoOn_rayPotential hm (norm_eq_of_mem_sphere p.2)
    exact ⟨hs.lt_iff_lt hr (M.energyRadius_nonneg ..), hs.lt_iff_lt (M.energyRadius_nonneg ..) hr⟩
  refine continuous_iff_continuousAt.mpr fun p => tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    by_cases hnonneg : 0 ≤ r
    · exact ((hV r).continuousAt.eventually_lt hE.continuousAt ((hcompare p hnonneg).1.mpr hr)).mono
        fun q hq => (hcompare q hnonneg).1.mp hq
    · exact Eventually.of_forall fun q => (lt_of_not_ge hnonneg).trans_le (M.energyRadius_nonneg ..)
  · intro r hr
    have hnonneg := (M.energyRadius_nonneg m p.2 p.1).trans hr.le
    exact (hE.continuousAt.eventually_lt (hV r).continuousAt ((hcompare p hnonneg).2.mpr hr)).mono
      fun q hq => (hcompare q hnonneg).2.mp hq

/-- Radial derivative of the potential at the inverse radius. -/
def energySlope (M : Model d) (m : Point d) (w : sphere (0 : Point d) 1) (v : ℝ) : ℝ :=
  fderiv ℝ M.V (m + M.energyRadius m w v • (w : Point d)) w

theorem energySlope_pos (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {v : ℝ} (hv : 0 < v) : 0 < M.energySlope m w v := by
  have hr := M.energyRadius_pos hm w hv
  exact (mul_pos M.hessianLowerBound_pos hr).trans_le (by
    simpa [energySlope] using M.radialSlope_lowerBound hm (w : Point d) hr.le)

theorem continuous_energySlope (M : Model d) {m : Point d} (hm : M.V m = 0) :
    Continuous (fun p : ℝ × sphere (0 : Point d) 1 => M.energySlope m p.2 p.1) := by
  have hw : Continuous (fun p : ℝ × sphere (0 : Point d) 1 => (p.2 : Point d)) :=
    continuous_subtype_val.comp continuous_snd
  exact ((M.V_smooth.fderiv_right (m := 1) (by decide)).continuous.comp
    (continuous_const.add ((M.continuous_energyRadius hm).smul hw))).clm_apply hw

/-- At every positive energy, the energy derivative of the radius is the reciprocal
radial derivative of the potential (G2.5). -/
theorem hasDerivAt_energyRadius (M : Model d) {m : Point d} (hm : M.V m = 0)
    (w : sphere (0 : Point d) 1) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (M.energyRadius m w) (M.energySlope m w v)⁻¹ v := by
  apply HasDerivAt.of_local_left_inverse
    ((M.continuous_energyRadius hm).comp (continuous_id.prodMk continuous_const)).continuousAt
    (M.hasDerivAt_rayPotential m w _) (M.energySlope_pos hm w hv).ne'
  exact (lt_mem_nhds hv).mono fun s hs => M.rayPotential_energyRadius hm w hs.le

end NestedSampling.Model
