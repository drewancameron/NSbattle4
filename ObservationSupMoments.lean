module

public import SamplerRawPaths
public import RecordCutSupBounds
public import CutoffSupMoments
public import EvidenceSupMoments

/-! # Row-uniform path moments for the full observation vector (G5.65) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ} {ι : Type*} [Fintype ι]

namespace finiteJumpExpansion
variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ClockInterval H → ι → ℝ}

/-- A realized finite-jump expansion is bounded, including its terminal value. -/
theorem bounded (hX : finiteJumpExpansion X) (ω : Ω) :
    BddAbove (range fun t => ‖X ω t‖) := by
  obtain ⟨κ,_,c,b,u,_,_,_,he⟩ := hX
  refine ⟨‖c ω‖ + ∑ j, ‖b j ω‖, forall_mem_range.mpr fun t => ?_⟩
  rw [he]
  apply (norm_add_le ..).trans (add_le_add ((c ω).norm_coe_le_norm t) ?_)
  apply (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  split
  · exact (b j ω).norm_coe_le_norm t
  · simp

/-- Fixed-time evaluation of a finite-jump expansion is Borel, including at a crossing. -/
theorem measurable_value (hX : finiteJumpExpansion X) (t : ClockInterval H) :
    Measurable (fun ω => X ω t) := by
  obtain ⟨κ,_,c,b,u,hc,hb,hu,he⟩ := hX
  simp_rw [he]
  apply (ContinuousMap.measurable_iff_eval.mp hc t).add
  apply Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (hu j))
    (ContinuousMap.measurable_iff_eval.mp (hb j) t) measurable_const

end finiteJumpExpansion

/-- All the physical component suprema on their original rows. -/
theorem observation_sup_moment_order (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (c : Coord m l) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      let U := supError H (fun ω t => fluctuation M F n ω t c)
      MemLp U p (runLaw M.toSamplerData n) ∧ lpNorm U p (runLaw M.toSamplerData n) ≤ C := by
  cases c with
  | record j => exact recordCut_sup_moment_order M F hH (.inl j) p hp
  | cut j => exact recordCut_sup_moment_order M F hH (.inr j) p hp
  | current => exact mass_sup_moment_order M F hH .current p hp
  | revealed => exact mass_sup_moment_order M F hH .revealed p hp
  | currentClock => exact clock_sup_moment_order M F hH .current p hp
  | revealedClock => exact clock_sup_moment_order M F hH .revealed p hp
  | live j => exact live_sup_moment_order M F hH j p hp
  | evidence => exact evidence_sup_moment_order M F hH p hp

/-- On a bounded finite vector path, taking the time supremum commutes with the
coordinate maximum norm. This also covers an empty selection. -/
private theorem pathSup_eq_norm_coordinate_sup (w : ℝ → ι → ℝ)
    (hb : BddAbove (range fun t : ClockInterval H => ‖w t‖)) :
    pathSup H w = ‖fun j => ⨆ t : ClockInterval H, |w t j|‖ := by
  let U (j : ι) := ⨆ t : ClockInterval H, |w t j|
  have h0 j : 0 ≤ U j := Real.iSup_nonneg fun _ => abs_nonneg _
  obtain ⟨B,hB⟩ := hb
  have hcoord (j : ι) : BddAbove (range fun t : ClockInterval H => |w t j|) :=
    ⟨B, forall_mem_range.mpr fun t => (norm_le_pi_norm (w t) j).trans (hB (mem_range_self t))⟩
  change pathSup H w = ‖U‖
  apply le_antisymm
  · refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
      (norm_nonneg _)
    exact (le_ciSup (hcoord j) t).trans ((Real.norm_of_nonneg (h0 j)).symm.le.trans (norm_le_pi_norm U j))
  · have hn : 0 ≤ pathSup H w := Real.iSup_nonneg fun _ => norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro j
    rw [Real.norm_of_nonneg (h0 j)]
    exact Real.iSup_le (fun t => (norm_le_pi_norm (w t) j).trans (le_ciSup ⟨B,hB⟩ t)) hn

/-- G5.65 simultaneously for any finite selection of the observation coordinates.
In particular the identity selection retains the full physical vector. The
polygon uses the original observations at every knot, including H. -/
theorem observation_pathSup_moment_order (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Coord m l) (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (fun t j => fluctuation M F n ω t (i j))
    let Y := fun n ω => pathSup H (fun t j => polygon H (n+2) (fluctuation M F n ω) t (i j))
    ∃ C : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ C := by
  intro X Y
  choose B hB using fun j => observation_sup_moment_order M F hH (i j) p hp
  refine ⟨∑ j, B j, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let w := fun ω t j => fluctuation M F n ω t (i j)
  let U := fun j => supError H (fun ω t => w ω t j)
  have hm (j) : MemLp (U j) p μ := (hB j n).1
  have hs : MemLp (∑ j, U j) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun j _ => hm j)
  have hrep := finiteJumpExpansion_fluctuation M F hH i n
  have hraw (ω) : X n ω = ‖fun j => U j ω‖ := pathSup_eq_norm_coordinate_sup (w ω) (hrep.bounded ω)
  have hX : AEMeasurable (X n) μ := by
    rw [funext hraw]
    exact (AEMeasurable.of_eval fun j => (hm j).aemeasurable).norm
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 H) (j) : Measurable (fun ω => w ω t j) :=
    (measurable_pi_apply j).comp (hrep.measurable_value ⟨t,ht⟩)
  have he (ω) : (fun t j => polygon H (n+2) (fluctuation M F n ω) t (i j)) =
      polygon H (n+2) (w ω) := by
    funext t j
    unfold polygon
    split_ifs <;> rfl
  have hY : Measurable (Y n) := by
    have heq (ω) : Y n ω = ‖polygonPath (by omega : 0 < n+2) H (w ω)‖ := by
      dsimp only [Y]
      rw [he]
      exact (ContinuousMap.norm_eq_iSup_norm (polygonPath (by omega : 0 < n+2) H (w ω))).symm
    rw [funext heq]
    exact (measurable_polygonPath (by omega) w hpoint).norm
  have hx (ω) : ‖X n ω‖ ≤ (∑ j, U j) ω := by
    rw [hraw, norm_norm, Finset.sum_apply]
    have h0 j : 0 ≤ U j ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => h0 j)).mpr fun j => ?_
    rw [Real.norm_of_nonneg (h0 j)]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ j)
  have hy (ω) : ‖Y n ω‖ ≤ (∑ j, U j) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    apply le_trans _ ((le_abs_self _).trans (hx ω))
    dsimp only [Y]
    rw [he]
    exact pathSup_polygon_le (by omega) (w ω) (hrep.bounded ω)
  have hnorm : lpNorm (∑ j, U j) p μ ≤ ∑ j, B j :=
    (lpNorm_sum_le (fun j _ => hm j) (by exact_mod_cast hp : (1:ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun j _ => (hB j n).2)
  exact ⟨hs.mono' hX.aestronglyMeasurable (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hnorm,
    hs.mono' hY.aestronglyMeasurable (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hnorm⟩

/-- Every integral path-supremum power is finite and row-uniform for both
versions of the same observation vector, starting from the first row. -/
theorem observation_pathSup_integral_pow (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (i : ι → Coord m l) (p : ℕ) :
    let X := fun n ω => pathSup H (fun t j => fluctuation M F n ω t (i j))
    let Y := fun n ω => pathSup H (fun t j => polygon H (n+2) (fluctuation M F n ω) t (i j))
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨C,hC⟩ := observation_pathSup_moment_order M F hH i p hp
  refine ⟨C ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hC n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

end NestedSampling
