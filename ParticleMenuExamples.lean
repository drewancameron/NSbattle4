module

public import ParticleMenuCompare
public import ParticleMenuBridge
public import ParticleMenuPeaksCrossing
public import ParticleMenuBand
public import ParticleMenuProduct

/-! # Fitted moves on two peaks and a curved band

A single fitted sampler covers all the crossings in each example. The
tolerance can be chosen after specifying the target level or band. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
open Menu
variable {m : ℕ}

namespace TwinPeaks

/-- Either scale is held fixed throughout the current birth. -/
def walks (m : ℕ) (b : Bool) (_ : Fin m) : Kernel ℝ ℝ :=
  intervalWalk (if b then 1/2 else 1/16)

def fit (b : ℝ) : Selector ℝ Bool :=
  switch _ (RandomRank.measurable_scoreRank unitDraw measurable_score)
    feature measurable_feature b

/-- The long scale is active at the cut where a single attempt bridges
the two components. The short scale is active on an interval ending
at the disappearance of the lower component. We locate no transition
relative to the saddle. One threshold works for stops on either side
of the saddle and at the saddle itself. -/
theorem physical_walk (hm : 0 < m) :
    ∃ (D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw score) (walks m))
      (b : ℝ), b ∈ Ioo (1/192) (41/576) ∧
      D.Comparison score (fit b) (D.switchClock feature b) ∧
      D.switchClock feature b (-Real.log (3/4)) = true ∧
      (∃ η > 0, η < Real.log 4 / 2 ∧
        (∀ s ∈ Icc 0 η, D.switchClock feature b s = true) ∧
        (∀ s ∈ Icc (Real.log 4 - η) (Real.log 4), D.switchClock feature b s = false)) ∧
      ∀ c : ℝ, 3 < c → c < 6 → ∃ δ : ℝ, 0 < δ ∧
        D.Stopped score (D.switchClock feature b) δ (-Real.log (RandomRank.above unitDraw score c)) := by
  obtain ⟨D,hD⟩ := Menu.atomlessCLT unitDraw measurable_score (fun x => (score_pos x).le)
    score_bound hm (walks m) (fun _ _ => by unfold walks; infer_instance)
    (fun _ _ => intervalWalk_reversible _)
  obtain ⟨b,hb,hne⟩ := good_threshold_between
    (D.continuous_fluidSpread measurable_feature abs_feature_le).measurable
    (show (1:ℝ)/192 < 41/576 by norm_num)
  have h : D.Comparison score (fit b) (D.switchClock feature b) :=
    hD.compare _ measurable_feature abs_feature_le (ae_restrict_of_ae hne)
  refine ⟨D,b,hb,h,?_,switch_intervals D ⟨hb.1,hb.2.trans (by norm_num)⟩,?_⟩
  · rw [D.clock_eq measurable_feature]
    exact (gate_eq_true).mpr (hb.2.trans_eq spread_two_peaks.symm)
  · intro c hc hu
    obtain ⟨δ,hδ,he⟩ := native_crossing D hc hu
    obtain ⟨_,hs⟩ := h.stopped hδ
    exact ⟨δ,hδ,hs.at_crossing (native_time_pos hc hu).le he⟩

end TwinPeaks

namespace CurvedRidge

/-- A single coordinate is redrawn from its prior before the strict rank
test. These proposals live on a line through the parent. -/
def axes (m : ℕ) (b : Bool) (_ : Fin m) : Kernel (ℝ × ℝ) (ℝ × ℝ) := axis unitDraw unitDraw b

def fit : Selector (ℝ × ℝ) Bool :=
  switch _ (RandomRank.measurable_scoreRank prior measurable_score)
    feature measurable_feature (15/256)

/-- The observed variance of a band indicator selects the coordinate.
The limiting selector switches at switchTime, positive by switchTime_mem. -/
theorem physical_axes (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score) (axes m),
      D.Comparison score fit (D.switchClock feature (15/256)) ∧
      (∀ s : ℝ, 0 ≤ s → (D.switchClock feature (15/256) s = true ↔ s < switchTime)) ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ : ℝ, 0 < δ ∧
        D.Stopped score (D.switchClock feature (15/256)) δ (bandTime w) := by
  obtain ⟨D,hD⟩ := Menu.atomlessCLT prior measurable_score (fun p => (score_pos p).le)
    score_bound hm (axes m) (fun _ _ => by unfold axes; infer_instance)
    (fun b _ => axis_reversible unitDraw unitDraw b)
  have h : D.Comparison score fit (D.switchClock feature (15/256)) :=
    hD.compare _ measurable_feature abs_feature_le (switch_ae_ne D)
  refine ⟨D,h,fun _ hs => switchClock_iff D hs,?_⟩
  intro w hw hu
  obtain ⟨δ,hδ,he⟩ := native_crossing D hw hu
  obtain ⟨_,hs⟩ := h.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hw hu).le he⟩

end CurvedRidge
end ParticleReview
