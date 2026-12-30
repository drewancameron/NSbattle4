module

public import ParticleSliceThree

/-! # Rank bands whose proposals preserve prior-null exclusions

A stage may keep its current seed. All other destinations satisfy each
specified almost sure property under the prior, at every seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X]

def Clean {π : Measure X} (l : List (Stage π)) : Prop :=
  ∀ s ∈ l, ∀ x, ∀ P : X → Prop, (∀ᵐ y ∂π, P y) → ∀ᵐ y ∂s.K x, y = x ∨ P y

theorem Clean.append {π : Measure X} {l k : List (Stage π)} (hl : Clean l) (hk : Clean k) :
    Clean (l ++ k) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (hl s) (hk s)

variable [MeasurableSingletonClass X] (π : Measure X) [IsProbabilityMeasure π]
    {z : X → ℝ} (hz : Measurable z) (hu : π.map z = unitDraw)

theorem clean_band {c : ℝ} (hc : 0 < c) (h2 : c ≤ 1/2) :
    Clean (band π hz hu hc h2) := by
  intro s hs x P hP
  have hcond (S : Set X) : ∀ᵐ y ∂π[|S], y = x ∨ P y :=
    (hP.filter_mono (Measure.AbsolutelyContinuous.ae_le cond_absolutelyContinuous)).mono fun _ hy => Or.inr hy
  have hid : ∀ᵐ y ∂Measure.dirac x, y = x ∨ P y := by simp
  have hswap : ∀ᵐ y ∂swap π hz hu hc h2 x, y = x ∨ P y := by
    rw [swap_apply]
    split
    · exact hcond _
    split
    · exact hcond _
    · exact hid
  simp only [band,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact hswap
  · change ∀ᵐ y ∂inner π hz hu hc h2 x, y = x ∨ P y
    rw [inner_apply]
    split
    · exact hcond _
    · exact hid
  · exact hswap

include hz hu in
theorem clean_dyadic (k : ℕ) :
    ∃ l : List (Stage π), l.length = 3*(k+1) ∧ Clean l ∧
      ∀ a, (1/2:ℝ)^(k+1) ≤ a → a ≤ 1 → Resets z a l := by
  induction k with
  | zero =>
    refine ⟨band π hz hu (c := 1/2) (by norm_num) le_rfl, rfl,
      clean_band π hz hu _ _, ?_⟩
    intro a ha ha1
    exact band_resets π hz hu _ _ (by simpa using ha) (by linarith)
  | succ k ih =>
    obtain ⟨l,hlen,hclean,hl⟩ := ih
    let c := (1/2:ℝ)^(k+1+1)
    have hc : 0 < c := by unfold c; positivity
    have he : 2*c = (1/2:ℝ)^(k+1) := by unfold c; rw [pow_succ]; ring
    have h2 : c ≤ 1/2 := by
      linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k+1)]
    refine ⟨band π hz hu hc h2 ++ l, ?_, Clean.append (clean_band π hz hu hc h2) hclean, ?_⟩
    · rw [List.length_append, hlen]
      change 3 + 3*(k+1) = 3*(k+1+1)
      omega
    intro a ha ha1
    rcases le_total a (2*c) with ha'|ha'
    · exact Resets.right (band_resets π hz hu hc h2 ha ha') hz l
    · exact Resets.left (hl a (he ▸ ha') ha1) _

include hz hu in
theorem clean_cover {b : ℝ} (hb : 0 < b) :
    ∃ l : List (Stage π), 0 < l.length ∧ Clean l ∧
      ∀ a, b ≤ a → a ≤ 1 → Resets z a l := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨l,hlen,hclean,hl⟩ := clean_dyadic π hz hu k
  refine ⟨l, by rw [hlen]; positivity, hclean, fun a ha => hl a ?_⟩
  rw [pow_succ]
  exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans (hk.le.trans ha)

end ParticleReview.Slice
