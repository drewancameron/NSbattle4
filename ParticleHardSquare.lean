module

public import ParticleHardVariation
public import ParticleHardStopped
public import ParticleHardSeparation

/-! # Physical hard ellipsoids on the unit square

For realised covariance shapes the independent uniform redraw is kept
exactly inside the open ellipsoid. The filtered proposal satisfies the common stopped report theorem. A single
simulator works for the regularised and raw fits. The full prior
version attaches a fresh tie coordinate to the proposed point. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
open Gate Menu
variable {m : ℕ} {τ δ t : ℝ}

namespace Hard
open CurvedRidge

/-- Any measurable bounded nonnegative score of positive mean, on the
full square prior. Both the fit and the test use the two physical axes. -/
theorem score_square {L : ℝ × ℝ → ℝ} (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) (ha : 0 < (prior {a | 0 < L a}).toReal) (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) (prior.prod unitDraw) (RandomRank.rank prior L)
        (Gate.base hm (fun _ => Kernel.const _ (prior.prod unitDraw))),
      let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
      let X := (measurable_fst (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let Y := (measurable_snd (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      D.MeanInference (fun p => L p.1) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ),
        (D.screened G).VectorComparison (fun p => L p.1)
          (matrixFit _ D.base_rank X Y hτ)
          (matrixClock (prior.prod unitDraw) (RandomRank.rank prior L)
            (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ) := by
  obtain ⟨D,h⟩ := Hard.scoreCLT prior hL h0 hb ha hm
  refine ⟨D,?_⟩
  intro G X Y
  have hG : Averaged G (fun _ => prior.prod unitDraw) 64 :=
    ellipsoid_averaged.pull measurable_fst (fun _ => measurePreserving_fst.map_eq)
  refine ⟨h,fun {_} hτ => ?_⟩
  exact h.compare_matrix G (B := 64) (by norm_num) (fun _ => hG) X Y
    (physical_coordinates_L2.1.comp_measurePreserving measurePreserving_fst)
    (physical_coordinates_L2.2.comp_measurePreserving measurePreserving_fst) hτ

end Hard

namespace CurvedRidge
open Hard

/-- A single lift for all positive ridges and all band half-widths.
At each band the same tolerance also covers the zero-trace example. -/
theorem physical_hard (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
        (Gate.base hm (ballBase m)),
      D.MeanInference score ∧
      (∀ (p : Shape) (j : Fin m) (a : ℝ × ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          (((D.screened ellipsoid).presentation p).draw j a) = Hard.move p a) ∧
      (D.screened ellipsoid).BorelVectorComparison score ballFit ballClock ∧
      (∀ {τ : ℝ} (hτ : 0 < τ), (D.screened ellipsoid).VectorComparison score
        (physicalBallFit hτ) (physicalBallClock hτ)) ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ > 0,
        (D.screened ellipsoid).VectorStopped score ballClock δ (bandTime w) ∧
        ∀ {τ : ℝ} (hτ : 0 < τ),
          (D.screened ellipsoid).VectorStopped score (physicalBallClock hτ) δ (bandTime w) := by
  obtain ⟨D,h⟩ := Hard.atomlessCLT prior measurable_score (fun a => (score_pos a).le) score_bound hm
  have hraw := h.compare_raw ellipsoid (B := 64) (by norm_num) (fun _ => ellipsoid_averaged)
    measurable_feature measurable_feature feature_L2 feature_L2
  have hreg := fun {τ : ℝ} (hτ : 0 < τ) => h.compare_matrix ellipsoid (B := 64)
    (by norm_num) (fun _ => ellipsoid_averaged) measurable_fst measurable_snd
    physical_coordinates_L2.1 physical_coordinates_L2.2 hτ
  refine ⟨D,h,fun p j a => (D.screened ellipsoid).draw_law p j a,hraw,hreg,?_⟩
  intro w hw hu
  obtain ⟨δ,hδ,he⟩ := native_crossing D hw hu
  obtain ⟨_,hs⟩ := hraw.stopped hδ
  refine ⟨δ,hδ,hs.at_crossing (native_time_pos hw hu).le he,fun {_} hτ => ?_⟩
  obtain ⟨_,hs'⟩ := (hreg hτ).stopped hδ
  exact hs'.at_crossing (native_time_pos hw hu).le he

theorem hard_walk_stopped {hm : 0 < m}
    {D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))} (hd : D.Projects) (hτ : 0 < τ)
    (stop : (D.screened ellipsoid).VectorStopped score (physicalBallClock hτ) δ t)
    (ε : ℝ) (hε : 0 < ε) :
    let H := D.screened ellipsoid
    let Q := fun p => (D.presentation ()).targetProduct (D.screenKernel ellipsoid p)
    Tendsto (fun n => targetLaw (Plateau.witness m hm) prior n {ζ | ∃ (a : ℝ) (x : ℝ × ℝ)
      (u : ℝ × ℝ → ℝ), Measurable u ∧ (∀ y, u y ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |Q (H.nextVector (physicalBallFit hτ) n ζ (H.targetIndex (physicalBallFit hτ) score δ n ζ)) a u x -
          Q (physicalBallClock hτ t) a u x|}) atTop (𝓝 0) :=
  hd.product_stopped ellipsoid (B := 64) (by norm_num) (fun _ => ellipsoid_averaged)
    (Mix.Covariance.measurable_features measurable_fst measurable_snd)
    (Mix.Covariance.integrable_features physical_coordinates_L2.1 physical_coordinates_L2.2)
    (continuous_shape hτ) stop ε hε

end CurvedRidge
end ParticleReview
