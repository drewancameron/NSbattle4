module

public import ParticleSliceBand

/-! # A finite sequence of stages above any positive mass floor

Each additional three-stage band halves the smallest covered mass.
At a shared endpoint either band's reset suffices. The entire list is
fixed before choosing the cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    {z : X → ℝ} (hz : Measurable z) (h : π.map z = unitDraw)
    (hr : ∀ {c : ℝ} (hc : 0 < c) (hu : c ≤ 1/2) {a : ℝ},
      c ≤ a → a ≤ 2*c → Resets z a (band π hz h hc hu))

include hr in
theorem cover_dyadic (k : ℕ) :
    ∃ l : List (Stage π), l.length = 3*(k+1) ∧
      ∀ a, (1/2:ℝ)^(k+1) ≤ a → a ≤ 1 → Resets z a l := by
  induction k with
  | zero =>
    refine ⟨band π hz h (c := 1/2) (by norm_num) le_rfl, rfl, ?_⟩
    intro a ha ha1
    exact hr _ _ (by simpa using ha) (by linarith)
  | succ k ih =>
    obtain ⟨l,hlen,hl⟩ := ih
    let c := (1/2:ℝ)^(k+1+1)
    have hc : 0 < c := by unfold c; positivity
    have he : 2*c = (1/2:ℝ)^(k+1) := by unfold c; rw [pow_succ]; ring
    have hu : c ≤ 1/2 := by
      linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k+1)]
    refine ⟨band π hz h hc hu ++ l, ?_, ?_⟩
    · rw [List.length_append, hlen]
      change 3 + 3*(k+1) = 3*(k+1+1)
      omega
    intro a ha ha1
    rcases le_total a (2*c) with ha'|ha'
    · exact Resets.right (hr hc hu ha ha') hz l
    · exact Resets.left (hl a (he ▸ ha') ha1) _

include hr in
theorem cover {b : ℝ} (hb : 0 < b) :
    ∃ l : List (Stage π), 0 < l.length ∧
      ∀ a, b ≤ a → a ≤ 1 → Resets z a l := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨l,hlen,hl⟩ := cover_dyadic π hz h hr k
  refine ⟨l, by rw [hlen]; positivity, fun a ha => hl a ?_⟩
  rw [pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans (hk.le.trans ha)

end ParticleReview.Slice
