module

public import ParticleAdaptivePhysicalRaw
import all ObservationSupMoments

/-! # G5.65 for the joint physical vector

Take the vector norm and the supremum on one physical row. The polygon
contracts this supremum, including on the last, possibly shortened cell.
The bounds allow repeated entries, an empty vector and a zero horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H c C : ℝ}

variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (F : Fin a → PhysicalTest d)

theorem measurable_physical_polygon_pathSup (H : ℝ) (n : ℕ) :
    Measurable (fun ω => pathSup H (S.physicalPolygon F H n ω)) := by
  have he (ω) : pathSup H (S.physicalPolygon F H n ω) = ‖S.physicalPolygonPath F H n ω‖ :=
    (ContinuousMap.norm_eq_iSup_norm (S.physicalPolygonPath F H n ω)).symm
  simp_rw [he]
  exact (S.measurable_physicalPolygonPath F H n).norm

include hc hcC hS

/-- Fixed records, moving cuts and both physical conventions have uniform
supremum moments at the requested integer order on this same row law. -/
theorem physical_sup_moment_order (hH : 0 ≤ H) (i : Fin a) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, ∀ n,
      let X := supError H (fun ω t => S.physicalValue F n ω t i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ B := by
  unfold physicalValue physicalObservation
  cases F i with
  | recordCut f =>
    exact S.recordCut_sup_moment_order κ hc hcC hS (fun _ : Fin 1 => f) hH 0 p hp
  | mass h =>
    obtain ⟨B,_,hb⟩ := S.scaledMass_sup_moment_order κ hc hcC hS h hH p hp
    exact ⟨B,hb⟩
  | logClock h =>
    obtain ⟨B,_,hb⟩ := S.scaledLogClock_sup_moment_order κ hc hcC hS h hH p hp
    exact ⟨B,hb⟩

/-- G5.65 for the whole vector with a common constant for the two paths. -/
theorem physical_pathSup_moment_order (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    let X := fun n ω => pathSup H (S.physicalValue F n ω)
    let Y := fun n ω => pathSup H (S.physicalPolygon F H n ω)
    ∃ B : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ B ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ B := by
  intro X Y
  choose B hB using fun i => S.physical_sup_moment_order κ hc hcC hS F hH i p hp
  refine ⟨∑ i, B i, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun i => supError H (fun ω t => S.physicalValue F n ω t i)
  have hm (i) : MemLp (U i) p μ := (hB i n).1
  have hs : MemLp (∑ i, U i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  have hrep := S.finiteJumpExpansion_physical F hH n
  have hx (ω) : ‖X n ω‖ ≤ (∑ i, U i) ω := by
    have he : X n ω = ‖fun i => U i ω‖ :=
      pathSup_eq_norm_coordinate_sup (S.physicalValue F n ω) (hrep.bounded ω)
    have hu (i) : 0 ≤ U i ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [he, norm_norm, Finset.sum_apply]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hu i)).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hu i)]
    exact Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i)
  have hy (ω) : ‖Y n ω‖ ≤ (∑ i, U i) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (pathSup_polygon_le (by omega : 0 < n+2) (S.physicalValue F n ω)
      (hrep.bounded ω)).trans ((le_abs_self _).trans (hx ω))
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, B i :=
    (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => (hB i n).2)
  exact ⟨hs.mono' (S.measurable_physical_pathSup F hH n).aestronglyMeasurable
      (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hb,
    hs.mono' (S.measurable_physical_polygon_pathSup F H n).aestronglyMeasurable
      (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hb⟩

/-- Every integer power, including zero, is integrable from the first row.
The bound is uniform over rows at a fixed horizon and moment order. -/
theorem physical_pathSup_integral_pow (hH : 0 ≤ H) (p : ℕ) :
    let X := fun n ω => pathSup H (S.physicalValue F n ω)
    let Y := fun n ω => pathSup H (S.physicalPolygon F H n ω)
    ∃ B : ℝ, ∀ n,
      (Integrable (fun ω => X n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, X n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) ∧
      (Integrable (fun ω => Y n ω ^ p) (runLaw M.toSamplerData n) ∧
        (∫ ω, Y n ω ^ p ∂runLaw M.toSamplerData n) ≤ B) := by
  intro X Y
  rcases p.eq_zero_or_pos with rfl | hp
  · exact ⟨1, fun n => by simp⟩
  obtain ⟨B,hB⟩ := S.physical_pathSup_moment_order κ hc hcC hS F hH p hp
  refine ⟨B ^ p, fun n => ?_⟩
  obtain ⟨hm,hx,hm',hy⟩ := hB n
  exact ⟨integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm hx,
    integral_nonneg_pow_bound hp (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hm' hy⟩

end ParticleReview.AdaptiveRule
