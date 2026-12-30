module

public import ParticleLocationLift
public import ParticleLocationStopped
public import ParticleHardReports

/-! # Adaptive inference for normalized location densities

One simulator is fixed for a positive walk length, physical prior,
rank and density family. The covariance fit can then use either the
raw or the regularized shape. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Location
open Menu Gate Mix.Covariance
variable {d m : ℕ} {E : Type*} [MeasurableSpace E] {M : Model d}
    {π : Measure E} [IsProbabilityMeasure π] {z L x y : E → ℝ} {τ δ : ℝ}

def Family.carried (F : Family E π) : Family (E × ℝ) (π.prod unitDraw) :=
  F.pull Prod.fst measurable_fst measurePreserving_fst.map_eq

section Prior
variable [StandardBorelSpace E] (F : Family E π)

theorem simulate (hz : Measurable z) (hu : π.map z = unitDraw) (hm : 0 < m) :
    Nonempty (Simulation (Plateau.witness m hm) z F) := by
  obtain ⟨e,he,hp,hr⟩ := Conull.exists_encoding _ (Conull.plane_uniform hm) π z hz hu
  obtain ⟨g,hg,law⟩ := F.exists_ticket_draw _ e he hp
  exact ⟨⟨e,he,hp,hz,hr,g,hg,law⟩⟩

theorem atomlessCLT (hL : Measurable L) [NullSingletonClass (π.map L)]
    (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) (hm : 0 < m) :
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank π L) F,
      S.lift.VectorInference L := by
  obtain ⟨S⟩ := simulate F (RandomRank.measurable_scoreRank π hL)
    (RandomRank.scoreRank_preserving π hL).map_eq hm
  have hz : ∀ᵐ a ∂π, 0 < L a := by
    have hn : ∀ᵐ v ∂π.map L, v ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with a ha
    exact lt_of_le_of_ne (h0 a) (Ne.symm ha)
  have ha : 0 < (π {a | 0 < L a}).toReal := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz,ENNReal.toReal_one]
    exact zero_lt_one
  obtain ⟨B,hB⟩ := hb
  exact ⟨S,S.lift.vectorInference hL h0 hB ha measureReal_le_one (positive_scoreRank_iff π hL h0)⟩

theorem scoreCLT (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a)
    (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C) (ha : 0 < (π {a | 0 < L a}).toReal) (hm : 0 < m) :
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.rank π L) F.carried,
      S.lift.VectorInference (fun p => L p.1) := by
  obtain ⟨S⟩ := simulate F.carried (RandomRank.measurable_rank π hL)
    (RandomRank.rank_preserving π hL).map_eq hm
  obtain ⟨B,hB⟩ := hb
  exact ⟨S,S.lift.vectorInference (hL.comp measurable_fst) (fun a => h0 a.1) (B := B)
    (fun a => hB a.1) ha measureReal_le_one (positive_rank_iff π hL h0)⟩

end Prior

namespace Simulation
variable [MeasurableEq E] {F : Family E π} (S : Simulation M z F)

theorem compare_matrix (h : S.lift.VectorInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) :
    S.lift.VectorComparison L (matrixFit z S.hz hx hy hτ) (matrixClock π z x y hτ) :=
  Menu.Lift.VectorInference.compare_integrable h (measurable_features hx hy)
    (integrable_features bx by') (continuous_shape hτ)

theorem compare_raw (h : S.lift.VectorInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π) :
    S.lift.BorelVectorComparison L (Gate.rawFit z S.hz hx hy)
      (value π z (features x y) rawShape) :=
  Menu.Lift.VectorInference.compare_raw_shape h hx hy bx by'

end Simulation
end ParticleReview.Location
