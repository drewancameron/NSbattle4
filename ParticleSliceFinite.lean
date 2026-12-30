module

public import ParticleSlicePool
public import ParticleSliceAlmost
public import ParticlePoolPhysical

/-! # A full finite pool also hits almost surely

A nonpositive deletion has cut at least q on a conull invariant set.
Each of the m fresh candidates contributes at least 1/(m+1) to its
chance of a positive replacement whenever its score is positive.
The argument uses independent full-prior candidates. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
open Pool Menu
variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {m : ℕ} {q : ℝ}

theorem pool_reaches (hm : 0 < m) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q) :
    Reaches π (blockLaw π m) z L (sample m z (fun _ => id)) (m * q / (m+1)) := by
  let S := {x | q ≤ z x} ∪ {x | 0 < L x}
  have hS : MeasurableSet S := (measurableSet_le measurable_const hz).union
    (measurableSet_lt measurable_const hL)
  have hv : ∀ᵐ x ∂π, x ∈ S := hs.mono fun x hx =>
    (le_or_gt q (z x)).imp id hx.mpr
  refine reaches hz hL h0 hb (measurable_sample m hz measurable_snd) hS hv
    (fun v x _ hx _ => pool_invariant π m hz hS hv (z v) hx) (by positivity) ?_ ?_
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact (mul_le_of_le_one_right (by positivity) hq1).trans (by linarith)
  · intro v x h hzero _
    exact pool_drift π m hz hu hL hq hq1 hs (h.resolve_right hzero) x

theorem pool_score_reaches (π : Measure X) [IsProbabilityMeasure π] (hm : 0 < m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) :
    let z := RandomRank.rank π L
    Reaches (π.prod unitDraw) (blockLaw (π.prod unitDraw) m) z (L ∘ Prod.fst)
      (sample m z (fun _ => id)) (m * (π {x | 0 < L x}).toReal / (m+1)) := by
  obtain ⟨B,hb⟩ := hb
  exact pool_reaches hm (RandomRank.measurable_rank π hL) (RandomRank.map_rank π hL)
    (hL.comp measurable_fst) (fun _ => h0 _) ⟨B,fun _ => hb _⟩ ha measureReal_le_one
    (positive_rank_iff π hL h0)

end ParticleReview.Slice
