-- Acceptance checks from the public umbrella alone.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace MenuTargets
open ParticleReview.Menu
variable {d m : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ}
    {K : Bool → Fin M.T → Kernel E E} {δ t : ℝ}

/-- Close the quantifiers on common variance for the fitted rule and its
clock reference, including moments at their own uncapped stops. -/
theorem posterior_pair {D : Menu.Lift M π z K} {C : Selector E Bool} {i : ℝ → Bool}
    (h : D.Comparison L C i) (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U, ∀ y, |u y| ≤ U) :
    ∃ t V : ℝ, 0 < t ∧ gapCentre π z L δ t = 0 ∧ 0 ≤ V ∧
      ∀ A : Selector E Bool, A = C ∨ A = clock E i →
        let Y := fun n ζ => D.targetPosterior A L u n ζ (D.targetIndex A L δ n ζ)
        let c := (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - c))
          atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
        Tendsto (fun n => Real.sqrt (population n) *
          ((∫ ζ, Y n ζ ∂targetLaw M π n) - c)) atTop (𝓝 0) ∧
        Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V) := by
  obtain ⟨t,ht⟩ := h.stopped hδ
  obtain ⟨V,hV,both⟩ := ht.posterior hu bu
  refine ⟨t,V,ht.positive,ht.crossing,hV,?_⟩
  rintro A (rfl | rfl)
  · exact (both A h.fitted).2
  · exact (both _ h.reference).2

section Plateau

/-- The likelihood can vanish on a positive mass or be entirely atomic.
The two proposed kernels receive the original target state. -/
theorem physical_plateau [StandardBorelSpace E] (hL : Measurable L)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B)
    (ha : 0 < (π {y | 0 < L y}).toReal) (hm : 0 < m)
    (P : Bool → Fin m → Kernel E E) (hp : ∀ i j, IsMarkovKernel (P i j))
    (hr : ∀ i j, (P i j).IsReversible π) (hu : Measurable u)
    (bu : ∃ U : ℝ, ∀ y, |u y| ≤ U) :
    ∃ (D : Menu.Lift (Plateau.witness m hm) (π.prod unitDraw) (RandomRank.rank π L)
      (fun i j => RandomRank.augment (P i j))) (bad : Set ℝ), bad.Countable ∧
      ∀ b ∉ bad, D.Comparison (fun p => L p.1)
        (switch _ (RandomRank.measurable_rank π hL) _ (hu.comp measurable_fst) b)
        (fun s => gate b (spreadAt (π.prod unitDraw) (RandomRank.rank π L) (fun p => u p.1) s)) := by
  obtain ⟨D,h⟩ := Menu.scoreCLT π hL h0 hb ha hm P hp hr
  obtain ⟨U,hU⟩ := bu
  exact ⟨D,h.all_switches (RandomRank.measurable_rank π hL) (hu.comp measurable_fst)
    (B := U) (fun p => hU p.1)⟩

end Plateau

/-- Test a strict hit exactly at the split and at the disconnected cut
where the long physical walk can bridge both components. -/
theorem saddle_and_gap (hm : 0 < m) :
    ∃ (D : Menu.Lift (Plateau.witness m hm) unitDraw
          (RandomRank.scoreRank unitDraw TwinPeaks.score) (TwinPeaks.walks m))
        (b δ₁ δ₂ : ℝ), 0 < δ₁ ∧ 0 < δ₂ ∧
      D.Comparison TwinPeaks.score (TwinPeaks.fit b) (D.switchClock TwinPeaks.feature b) ∧
      D.Stopped TwinPeaks.score (D.switchClock TwinPeaks.feature b) δ₁ (-Real.log (15/16)) ∧
      D.Stopped TwinPeaks.score (D.switchClock TwinPeaks.feature b) δ₂ (-Real.log (3/4)) ∧
      D.switchClock TwinPeaks.feature b (-Real.log (3/4)) = true := by
  obtain ⟨D,b,_,h,hb,_,all⟩ := TwinPeaks.physical_walk hm
  obtain ⟨δ₁,h₁,hs⟩ := all (7/2) (by norm_num) (by norm_num)
  obtain ⟨δ₂,h₂,hg⟩ := all 4 (by norm_num) (by norm_num)
  rw [TwinPeaks.above_saddle] at hs
  rw [TwinPeaks.above_four] at hg
  exact ⟨D,b,δ₁,δ₂,h₁,h₂,h,hs,hg,hb⟩

open CurvedRidge in
theorem nonconvex (hm : 0 < m) :
    ¬ Convex ℝ (band (1/128) ∩ Ioo 0 1 ×ˢ Ioo 0 1) ∧
    ∃ (D : Menu.Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score) (axes m))
      (δ : ℝ), 0 < δ ∧ D.Comparison score fit (D.switchClock feature (15/256)) ∧
        D.Stopped score (D.switchClock feature (15/256)) δ (bandTime (1/128)) := by
  obtain ⟨D,h,_,all⟩ := physical_axes hm
  obtain ⟨δ,hδ,hs⟩ := all (1/128) (by norm_num) (by norm_num)
  exact ⟨not_convex_band (by norm_num) (by norm_num),D,δ,hδ,h,hs⟩

end MenuTargets

#print axioms MenuTargets.posterior_pair
#print axioms MenuTargets.physical_plateau
#print axioms MenuTargets.saddle_and_gap
#print axioms MenuTargets.nonconvex
#print axioms AdaptiveRule.Follows.common
#print axioms AdaptiveRule.Follows.psd
#print axioms menuTotalLaw
#print axioms Menu.Lift.trajectory_identDistrib
#print axioms Menu.Lift.deadline_miss_rate
#print axioms Menu.Lift.deadline_posterior_limit
#print axioms Menu.Lift.Stopped.evidence_original
#print axioms Menu.Lift.Stopped.posterior_original
#print axioms TwinPeaks.physical_walk
#print axioms CurvedRidge.physical_axes
