module

public import ParticleGrowingRow
public import ParticleGrowingSelectionOrder

/-! # Conservation and monotone cuts at arbitrary widths

G2T.6 with K simultaneous removals. The order and frozen pool at
event j determine all K slot substitutions. A walk may retain a tied
parent but cannot increase the maximum mass past this event's cut. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) (ω : Noise M k)

theorem live_victim (j : ℕ) (a : Slot k) :
    live S k ω (j+1) (victims M k (live S k ω j) (ω.2 j).1 a) = birth S k ω (j+1) a :=
  substitute_at _ _ (children S k (live S k ω j) (ω.2 j)) (victims_injective M k _ _) a

theorem live_survivor (j : ℕ) (i : Pool k) :
    let a := survivor M k (live S k ω j) (ω.2 j).1 i
    live S k ω (j+1) a = live S k ω j a :=
  substitute_off _ _ (children S k (live S k ω j) (ω.2 j)) _
    (survivor_ne_victim M k (live S k ω j) (ω.2 j).1 i)

theorem mass_draw_le_cut (X : Label n → Point d) (o : OrderCode n) (u : Block M k) :
    M.mass (draw S k X o u) ≤ cut M k X o := by
  unfold draw
  rcases S.walk_eq_or_lt (cut M k X o) (X (survivor M k X o u.1)) u.2 with h | h
  · rw [h]
    exact mass_survivor_le_cut M k X o _
  · exact h.le

theorem mass_live_succ_le_threshold (j : ℕ) (i : Label n) :
    M.mass (live S k ω (j+1) i) ≤ threshold S k ω j := by
  let X := live S k ω j
  let e := ω.2 j
  rcases label_cases M k X e.1 i with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [ha,live_survivor]
    exact mass_survivor_le_cut M k X e.1 a
  · rw [ha,live_victim]
    exact mass_draw_le_cut S k X e.1 (e.2 a)

theorem antitone_threshold : Antitone (threshold S k ω) :=
  antitone_nat_of_succ_le fun j => mass_live_succ_le_threshold S k ω j
    (victims M k (live S k ω (j+1)) (ω.2 (j+1)).1 (Fin.last k.val))

/-- The K newborn marks replace exactly the K deleted marks. -/
theorem liveSum_succ_sub (j : ℕ) (f : Point d → ℝ) :
    (∑ i, f (live S k ω (j+1) i)) - (∑ i, f (live S k ω j i)) =
      (∑ a, f (birth S k ω (j+1) a)) - (∑ a, f (deleted S k ω (j+1) a)) := by
  let X := live S k ω j
  let o := (ω.2 j).1
  rw [← partition_sum M k X o (fun i => f (live S k ω (j+1) i)),
    ← partition_sum M k X o (fun i => f (live S k ω j i))]
  simp only [X,o,live_victim,live_survivor,add_sub_add_left_eq_sub]
  rfl

end ParticleReview.Growing
