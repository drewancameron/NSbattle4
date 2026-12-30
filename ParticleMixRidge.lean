module

public import ParticleMixSingular
public import ParticleMixCollapse

/-! # Stopping at a jump of the fitted covariance rule

The two features are identical on the square. Their covariance is
singular even before the trace vanishes. The comparison includes a stop
exactly at the jump and stops on either side of it. The weight at that
single time need not be tracked to obtain the report laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.CurvedRidge
open Menu
variable {m : ℕ}

theorem feature_L2 : MemLp feature 2 prior :=
  MemLp.of_bound measurable_feature.aestronglyMeasurable _ (ae_of_all _ abs_feature_le)

/-- One lift for every positive tolerance, including every band crossing
with half-width strictly between zero and one half. -/
theorem physical_raw (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score) (axes m),
      D.BorelComparison score rawFit rawClock ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ : ℝ, 0 < δ ∧
        D.MixStopped score rawClock δ (bandTime w) := by
  obtain ⟨D,hD⟩ := Mix.atomlessCLT prior measurable_score (fun p => (score_pos p).le)
    score_bound hm (axes m) (fun _ _ => by unfold axes; infer_instance)
    (fun b _ => axis_reversible unitDraw unitDraw b)
  have h : D.BorelComparison score rawFit rawClock :=
    hD.compare_raw_L2 measurable_feature measurable_feature feature_L2 feature_L2
  refine ⟨D,h,?_⟩
  intro w hw hu
  obtain ⟨δ,hδ,he⟩ := native_crossing D hw hu
  obtain ⟨_,hs⟩ := h.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hw hu).le he⟩

/-- At every later event the actual fitted rule uses one half, outside
a single exceptional event whose probability is smaller than any power
of the inverse population. -/
theorem raw_half_rate {d : ℕ} {M : Model d}
    (D : Lift M prior (RandomRank.scoreRank prior score) (axes M.T))
    {s : ℝ} (hs : bandTime (1/8) < s) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw M prior n).real
      {ζ | ∃ k ≥ completed n s, (D.nextWeight rawFit n ζ k : ℝ) ≠ 1/2}) atTop (𝓝 0) := by
  have ht : 0 ≤ bandTime (1/8) := (native_time_pos (by norm_num) (by norm_num)).le
  exact D.raw_flat_rate measurable_feature measurable_feature feature_L2 feature_L2
    ht ((rawTrace_eq_zero_iff ht).mpr le_rfl) hs p

end ParticleReview.CurvedRidge
