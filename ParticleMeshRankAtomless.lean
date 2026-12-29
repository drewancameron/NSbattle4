module

public import ParticleMeshShiftCube
public import ParticleMeshShiftGap
public import ParticleMeshShiftPacking
public import ParticleMeshShiftTail

/-! # No atoms in the limiting mesh rank moment for powers up to one

Use many translated grids on the same stream. Their iterated marginal
limits agree, yet a large total at a fixed rank and a small total near
zero force separation on that stream. No path construction or independence
between grids is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {p u : ℝ}

/-- First choose the cap and translation length. Then refine the powered
grid and finally choose a population threshold for that grid. -/
theorem meshShiftGrid_separation (hx : M.V x = 0) (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1)
    (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ h δ : ℝ, 0 < h ∧ 0 < δ ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | ¬ ∀ a b : Fin m, a < b →
        δ ≤ meshShiftGrid M p u (a.val * h) j n ω -
          meshShiftGrid M p u (b.val * h) j n ω} ≤ ε := by
  obtain ⟨R,hR,hlarge⟩ := mesh_shift_large M hx u (half_pos he)
  obtain ⟨c,hc,hgap⟩ := mesh_shift_gap hp hp1 hu hR
  have hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hle : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,hh,hh1,hsmall⟩ := (hpos.and (hle.and
      (mesh_shift_small M hx u m hc (half_pos he)))).exists
  obtain ⟨δ,hδ,hgrid⟩ := hgap h hh hh1
  refine ⟨h,δ,hh,hδ,?_⟩
  filter_upwards [hgrid] with j hj
  filter_upwards [hlarge,hsmall] with n hn hs
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hn hs).trans_eq (add_halves ε)))
  intro ω hw
  by_contra! hbad
  simp only [mem_union,mem_ofPred_eq,not_or,not_lt] at hbad
  let Y := fun a => meshTotal M a n ω (meshIndex u n)
  have hm : Monotone Y := fun _ _ h => meshTotal_mono M h n ω _
  change 0 < h at hh
  apply hw
  intro a b hab
  have hstep {i k : ℕ} (hik : i < k) : (i:ℝ)*h + h ≤ k*h := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hik) hh.le
  exact hj Y _ _ hm (meshTotal_nonneg ..) (by positivity) (hstep hab)
    ((hm (hstep b.isLt)).trans hbad.2) hbad.1

/-- Every singleton has zero probability. The time endpoint uses p ≤ 1/2. -/
theorem meshRankLaw_atomless (hu : 0 < u) (hp : 0 < p) (hp1 : p ≤ 1) :
    NullSingletonClass (meshRankLaw M hu hp : Measure ℝ) := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  exact mesh_shift_atomless M (meshShiftGrid M p u) (meshShiftGrid_measurable M p u)
    (fun _ hl => meshShiftGrid_limit M hx hu hp hl) (meshShiftGrid_separation M hx hu hp hp1)

end ParticleReview.Shrinking
