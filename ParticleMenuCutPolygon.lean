module

public import ParticleMenuCutModulus
public import ParticleAdaptiveCutSup
public import ParticleReports
import RecordCutSupMoments

/-! # Polygon tightness and moments under walk selection

G5.31 keeps the actual final value in the shortened cell. The uniform
approximation error controls all evaluations, and the raw supremum
moments bound the polygon, including for an empty test list. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H : ℝ} {P : Type} (S : AdaptiveRule M)
    (W : WalkFamily M P) (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- G5.31. The supremum and the finite maximum both precede integration. -/
theorem menu_recordCut_polygon_error (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    let E := fun n ω => pathSup H (S.recordCutValue F n ω - S.recordCutPolygon F H n ω)
    (∀ n, Measurable (E n)) ∧ RowL2 M E :=
  polygon_pathSup_error_of_timeModulus hH (runLaw M.toSamplerData) (S.recordCutValue F)
    (fun n t _ => S.measurable_recordCutValue F n t)
    (fun n ω t ht i => S.continuousWithinAt_recordCutValue F n ω i t ht.1)
    (fun n => S.recordCut_raw_bound F n H)
    (fun i _ => S.menu_recordCut_modulus W E hsel F hH i)

theorem menu_recordCut_tight (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) (i : Fin a) :
    IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map
      (S.recordCutPolygonCoord F H n i)) := by
  apply isTightMeasureSet_of_asymptotic_timeModulus_lpNorm hH _ _
    (fun n => S.measurable_recordCutPolygonCoord F H n i)
  · let z : ClockInterval H := ⟨0,le_rfl,hH⟩
    have hf := (F i).test_measurable M 0
    have bf := (F i).test_bounded M 0
    have he (n) (ω : Noise M.toSamplerData n) : S.recordCutPolygonCoord F H n i ω z =
        S.fixedRecordPath n hH hf bf ω z := by
      change polygon H (n+2) (S.recordCutValue F n ω) 0 i = S.recordCutValue F n ω 0 i
      by_cases h0 : H = 0
      · simp [polygon,h0]
      · simp [polygon,h0,Ne.symm h0]
    change IsTightMeasureSet (range fun n => (runLaw M.toSamplerData n).map
      (fun ω => S.recordCutPolygonCoord F H n i ω z))
    simp_rw [he]
    exact isTightMeasureSet_map_continuous_comp (X := fun n => S.fixedRecordPath n hH hf bf)
      (f := fun x : C(ClockInterval H, ℝ) => x z) _ (fun n => S.measurable_fixedRecordPath n hH hf bf)
      (S.isTightMeasureSet_fixedRecordPath _ E hsel hH hf bf) (continuous_eval_const z)
  · intro ε hε
    exact polygon_timeModulus_lpNorm_of_raw i (S.recordCutValue F)
      (fun n ω => ⟨_, (S.recordCut_raw_bound F n H i).choose_spec ω⟩)
      (fun n δ => (continuous_timeModulus δ).measurable.comp (S.measurable_recordCutPolygonCoord F H n i))
      (fun _ => S.menu_recordCut_modulus W E hsel F hH i) hε

/-- All integer norm moments of the continuous polygon follow from
coordinate bounds on the original records and cuts. -/
theorem menu_recordCut_polygon_moment (hH : 0 ≤ H) (F : Fin a → RecordCutTest d)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, ∀ n,
      Integrable (fun ω => ‖S.recordCutPolygonPath F H n ω‖ ^ p) (runLaw M.toSamplerData n) ∧
      (∫ ω, ‖S.recordCutPolygonPath F H n ω‖ ^ p ∂runLaw M.toSamplerData n) ≤ C := by
  choose B hB using fun i => S.menu_recordCut_moments W E hsel hH F i p hp
  refine ⟨(∑ i, B i) ^ p, fun n => ?_⟩
  let U := fun i => supError H (fun ω t => S.recordCutValue F n ω t i)
  let μ := runLaw M.toSamplerData n
  have hm (i) : MemLp (U i) p μ := (hB i n).1
  have hs : MemLp (∑ i, U i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  have hx (ω) : ‖‖S.recordCutPolygonPath F H n ω‖‖ ≤ (∑ i, U i) ω := by
    rw [norm_norm, ContinuousMap.norm_eq_iSup_norm, Finset.sum_apply]
    refine (pathSup_polygon_le (by omega : 0 < n+2) (S.recordCutValue F n ω)
      ((S.finiteJumpExpansion_recordCut F hH n).bounded ω)).trans ?_
    have hu (i) : 0 ≤ U i ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    have h0 : 0 ≤ ∑ i, U i ω := Finset.sum_nonneg fun i _ => hu i
    refine Real.iSup_le (fun t => (pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_) h0
    apply le_trans _ (Finset.single_le_sum (f := fun i => U i ω) (fun i _ => hu i) (Finset.mem_univ i))
    exact le_ciSup (f := fun s : ClockInterval H => |S.recordCutValue F n ω s i|)
      ⟨_,forall_mem_range.mpr ((S.recordCut_raw_bound F n H i).choose_spec ω)⟩ t
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, B i :=
    (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => (hB i n).2)
  exact integral_nonneg_pow_bound hp (fun _ => norm_nonneg _)
    (hs.mono' (S.measurable_recordCutPolygonPath F H n).norm.aestronglyMeasurable (ae_of_all _ hx))
    ((lpNorm_mono_real hs hx).trans hb)

/-- The uniform fourth moment bound gives a finite second moment
for the limiting path law. -/
theorem menu_recordCut_limit_memLp (hH : 0 ≤ H) (F : Fin a → RecordCutTest d)
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}
    (hQ : TendstoInDistribution (S.recordCutPolygonPath F H) atTop id
      (runLaw M.toSamplerData) Q.toMeasure) : MemLp id 2 Q.toMeasure := by
  obtain ⟨C,hC⟩ := S.menu_recordCut_polygon_moment W E hsel hH F (2*2) (by decide)
  have h := hQ.continuous_comp (g := fun w => ‖w‖ ^ 2) (continuous_norm.pow 2)
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
  exact (integral_tendsto_of_dist_and_row_sq_bound h (B := C)
    (fun n => by simpa only [Function.comp_apply, ← pow_mul] using hC n)).1

end ParticleReview.AdaptiveRule
