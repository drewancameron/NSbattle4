module

public import ParticleMenuCrossing
public import ParticleMenuPeaks
public import ParticleTwinPeaksSaddle

/-! # Native fixed-tolerance crossings for the two peaks

Each level strictly between three and six determines a positive time
through its exact prior mass. At this time the strict rank cut agrees
with the strict score cut almost surely, including at the saddle. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.TwinPeaks

variable {c : ℝ}

theorem native_time_pos (hc : 3 < c) (hu : c < 6) :
    0 < -Real.log (RandomRank.above unitDraw score c) :=
  neg_pos.mpr (Real.log_neg (above_mem_Ioo hc hu).1 (above_mem_Ioo hc hu).2)

theorem native_cut (hc : 3 < c) (hu : c < 6) :
    ∀ᵐ x ∂unitDraw, RandomRank.scoreRank unitDraw score x <
      r (-Real.log (RandomRank.above unitDraw score c)) ↔ c < score x := by
  rw [r, neg_neg, Real.exp_log (above_mem_Ioo hc hu).1]
  filter_upwards [ae_scoreRank_cut c] with x hx
  exact Iff.of_eq hx

variable {d : ℕ} {M : Model d} {ι : Type} {K : ι → Fin M.T → Kernel ℝ ℝ}
  (D : Menu.Lift M unitDraw (RandomRank.scoreRank unitDraw score) K)

include D in
/-- A positive tolerance puts the native crossing at the prescribed level. -/
theorem native_crossing (hc : 3 < c) (hu : c < 6) :
    ∃ δ : ℝ, 0 < δ ∧ Menu.gapCentre unitDraw (RandomRank.scoreRank unitDraw score) score δ
      (-Real.log (RandomRank.above unitDraw score c)) = 0 := by
  let g : PositivePayoff d :=
    { value := score ∘ D.encode
      measurable := measurable_score.comp D.measurable_encode
      pos := fun x => score_pos (D.encode x)
      bound := 6
      bounded := fun x => (abs_of_pos (score_pos (D.encode x))).trans_le (score_le _) }
  obtain ⟨δ,hδ,_,hgap⟩ := g.crossing_at_mass M (above_mem_Ioo hc hu).1 (above_mem_Ioo hc hu).2
  refine ⟨δ,hδ,?_⟩
  rw [← D.gap_eq (RandomRank.measurable_scoreRank unitDraw measurable_score) measurable_score]
  exact hgap

end ParticleReview.TwinPeaks
