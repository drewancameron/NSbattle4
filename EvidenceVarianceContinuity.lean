module

public import Solution

/-! # Continuity of the deterministic evidence variance

Use one limit law on the entire clock interval. The first and second path
supremum moments dominate every evaluation and every product of evaluations,
including the integrated evidence coordinate at both endpoints.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {U t : ℝ}

/-- Every prescribed pair of coordinates has a jointly continuous covariance
on the compact clock square. -/
theorem continuous_limitCov_clock (M : Model d) (F : Tests M m l) (hU : 0 ≤ U)
    (i j : Coord m l) :
    Continuous (fun p : ClockInterval U × ClockInterval U => limitCov M F p.1 i p.2 j) := by
  obtain ⟨ν,hg,_,_,hm,_⟩ := (generalJointCLT M F U hU).2.2.2.2.1
  let W := LimitPaths U (Coord m l)
  have hs (w : W) : pathSup U (pathValue w) = ‖w‖ := by
    rw [ContinuousMap.norm_eq_iSup_norm, pathSup]
    exact iSup_congr fun s => by simp [pathValue,s.2]
  have hb (s : ClockInterval U) (c : Coord m l) (w : W) : ‖w s c‖ ≤ ‖w‖ :=
    (norm_le_pi_norm (w s) c).trans (w.norm_coe_le_norm s)
  have he (s : ClockInterval U) (c : Coord m l) :
      Continuous (fun w : W => w s c) :=
    (continuous_apply c).comp (continuous_eval_const s)
  have h₁ (c : Coord m l) :
      Continuous (fun s : ClockInterval U => ∫ w : W, w s c ∂ν.toMeasure) := by
    refine continuous_of_dominated (bound := fun w => ‖w‖)
      (fun s => (he s c).aestronglyMeasurable)
      (fun s => ae_of_all _ (hb s c)) ?_
      (ae_of_all _ fun w => (continuous_apply c).comp w.continuous)
    simpa only [hs, pow_one] using hm.finiteLimit 1
  have h₂ : Continuous (fun p : ClockInterval U × ClockInterval U =>
      ∫ w : W, w p.1 i * w p.2 j ∂ν.toMeasure) := by
    refine continuous_of_dominated (bound := fun w => ‖w‖ ^ 2)
      (fun p => ((he p.1 i).mul (he p.2 j)).aestronglyMeasurable)
      (fun p => ae_of_all _ fun w => ?_) ?_ (ae_of_all _ fun w => ?_)
    · rw [norm_mul, sq]
      exact mul_le_mul (hb p.1 i w) (hb p.2 j w) (norm_nonneg _) (norm_nonneg _)
    · simpa only [hs] using hm.finiteLimit 2
    · exact ((continuous_apply i).comp (w.continuous.comp continuous_fst)).mul
        ((continuous_apply j).comp (w.continuous.comp continuous_snd))
  refine (h₂.sub (((h₁ i).comp continuous_fst).mul ((h₁ j).comp continuous_snd))).congr ?_
  intro p
  simpa only [covEntry, pathValue, dite_eq_left p.1.2, dite_eq_left p.2.2,
    Function.comp_apply, Pi.mul_apply, Pi.sub_apply] using hg.1 p.1 p.2 i j

/-- The fixed-horizon evidence variance is continuous up to both endpoints. -/
theorem continuousOn_evidenceVariance (M : Model d) (F : Tests M m l) (hU : 0 ≤ U) :
    ContinuousOn (fun s => limitCov M F s .evidence s .evidence) (Icc 0 U) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_limitCov_clock M F hU .evidence .evidence).comp
    (continuous_id.prodMk continuous_id)

/-- In particular a positive deterministic crossing admits a two-sided
continuity neighborhood without fixing an upper horizon in the statement. -/
theorem continuousAt_evidenceVariance (M : Model d) (F : Tests M m l) (ht : 0 < t) :
    ContinuousAt (fun s => limitCov M F s .evidence s .evidence) t :=
  (continuousOn_evidenceVariance M F (U := t+1) (by linarith)).continuousAt
    (Icc_mem_nhds ht (by linarith))

end NestedSampling
