module

public import ParticleBatchHistory

/-! # Conservation and monotone cutoffs for two simultaneous deaths -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch
variable {d n : ℕ} (M : Model d)

theorem partition_sum (X : Label (n+1) → Point d) (o : OrderCode (n+1))
    (g : Label (n+1) → ℝ) :
    (∑ i, g i) = g (first M X o) + g (second M X o) + ∑ j, g (survivor M X o j) := by
  let σ := decodeOrder (n+1) o
  rw [← Equiv.sum_comp σ g, Fin.sum_univ_succAbove _ (σ.symm (first M X o)),
    σ.apply_symm_apply, Fin.sum_univ_succAbove _ (index M X o), ← add_assoc]
  rfl

variable {M} (S : RefreshSchedule M) (n : ℕ) (ω : Noise M n)

/-- The threshold used by batch k+1, after revealing its order. -/
def threshold (k : ℕ) := cut M (live S n ω k) (ω.2 k).1

theorem live_first (k : ℕ) :
    live S n ω (k+1) (first M (live S n ω k) (ω.2 k).1) = (birth S n ω (k+1)).1 := by
  rw [live,Function.update_of_ne (second_ne_first M _ _).symm,Function.update_self]
  rfl

theorem live_second (k : ℕ) :
    live S n ω (k+1) (second M (live S n ω k) (ω.2 k).1) = (birth S n ω (k+1)).2 := by
  rw [live,Function.update_self]
  rfl

theorem live_survivor (k : ℕ) (j : Fin (n+1)) :
    let i := survivor M (live S n ω k) (ω.2 k).1 j
    live S n ω (k+1) i = live S n ω k i := by
  dsimp only
  rw [live,Function.update_of_ne (survivor_ne_second M _ _ _),
    Function.update_of_ne (survivor_ne_first M _ _ _)]

theorem mass_draw_le_cut (X : Label (n+1) → Point d) (o : OrderCode (n+1)) (u : Block M n) :
    M.mass (draw S X o u) ≤ cut M X o := by
  rw [draw_eq]
  rcases S.walk_eq_or_lt (cut M X o) (X (survivor M X o u.1)) u.2 with h | h
  · rw [h]
    exact mass_survivor_le_cut M X o _
  · exact h.le

theorem mass_live_succ_le_threshold (k : ℕ) (i : Label (n+1)) :
    M.mass (live S n ω (k+1) i) ≤ threshold S n ω k := by
  let X := live S n ω k
  let e := ω.2 k
  by_cases h₁ : i = first M X e.1
  · rw [h₁,live_first]
    exact mass_draw_le_cut S n X e.1 e.2.1
  by_cases h₂ : i = second M X e.1
  · rw [h₂,live_second]
    exact mass_draw_le_cut S n X e.1 e.2.2
  obtain ⟨j,rfl⟩ := (mem_range_survivor M X e.1 i).mpr ⟨h₁,h₂⟩
  rw [live_survivor]
  exact mass_survivor_le_cut M X e.1 j

theorem antitone_threshold : Antitone (threshold S n ω) :=
  antitone_nat_of_succ_le fun k => mass_live_succ_le_threshold S n ω k
    (second M (live S n ω (k+1)) (ω.2 (k+1)).1)

theorem liveSum_succ_sub (k : ℕ) (f : Point d → ℝ) :
    (∑ i, f (live S n ω (k+1) i)) - (∑ i, f (live S n ω k i)) =
      f (birth S n ω (k+1)).1 + f (birth S n ω (k+1)).2 -
        (f (deleted S n ω (k+1)).1 + f (deleted S n ω (k+1)).2) := by
  let X := live S n ω k
  let o := (ω.2 k).1
  rw [partition_sum M X o (fun i => f (live S n ω (k+1) i)),
    partition_sum M X o (fun i => f (live S n ω k i))]
  simp only [X,o,live_first,live_second,live_survivor,add_sub_add_right_eq_sub]
  rfl

end ParticleReview.Batch
