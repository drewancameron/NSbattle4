module

public import ParticleConullReports

/-! # Exact first-hit semantics on the rank-based target cloud

These deterministic statements also hold on target input streams outside
the range of the coupling. A rejected attempt keeps the
current state and its rank, including any earlier accepted moves. Each
accepted attempt strictly improves on the victim, so the maximum rank
is nonincreasing. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E)

theorem targetWalk_rank_le (z x : E) (w : Fin M.T → Point d × ℝ) :
    P.rank (P.walk (P.likelihood z) x w) ≤ max (P.rank x) (P.rank z) := by
  let step := fun y i => P.step i (P.likelihood z) y (w i)
  have h (l : List (Fin M.T)) (y : E) (hy : P.rank y ≤ max (P.rank x) (P.rank z)) :
      P.rank (l.foldl step y) ≤ max (P.rank x) (P.rank z) := by
    induction l generalizing y with
    | nil => exact hy
    | cons i l ih =>
      apply ih
      dsimp only [step,Presentation.step]
      split
      next hz =>
        apply le_trans _ (le_max_right _ _)
        exact ((sub_lt_sub_iff_left (1 : ℝ)).mp hz).le
      exact hy
  exact h _ x (le_max_left _ _)

theorem antitone_targetCurrentMass (n : ℕ) (ζ : TargetNoise M E n) :
    Antitone (P.targetCurrentMass n ζ) := by
  apply antitone_nat_of_succ_le
  intro k
  have hb (i : Label n) : P.rank (P.targetLive n ζ k i) ≤ P.targetCurrentMass n ζ k :=
    Finset.le_sup' (fun j => P.rank (P.targetLive n ζ k j)) (Finset.mem_univ i)
  apply Finset.sup'_le
  intro i _
  simp only [targetLive,Function.update_apply]
  split
  · exact (P.targetWalk_rank_le _ _ _).trans (max_le (hb _) (hb _))
  · exact hb i

theorem targetHit_le (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    P.targetHit H b n ζ ≤ completed n H :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem lt_targetHit_iff (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) :
    j < P.targetHit H b n ζ ↔ j < completed n H ∧ r b ≤ P.targetCurrentMass n ζ j := by
  constructor
  · intro h
    refine ⟨h.trans_le (P.targetHit_le H b n ζ), ?_⟩
    by_contra! hc
    have hin : ((Finset.range (completed n H)).filter
        fun k => r b ≤ P.targetCurrentMass n ζ k) ⊆ Finset.range j := by
      intro k hk
      apply Finset.mem_range.mpr
      exact lt_of_not_ge fun hj => hc.not_ge ((Finset.mem_filter.mp hk).2.trans
        (P.antitone_targetCurrentMass n ζ hj))
    exact h.not_ge ((Finset.card_le_card hin).trans_eq (Finset.card_range _))
  · rintro ⟨hj,hm⟩
    have hin : Finset.range (j+1) ⊆ ((Finset.range (completed n H)).filter
        fun k => r b ≤ P.targetCurrentMass n ζ k) := by
      intro k hk
      have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hkj.trans_lt hj),
        hm.trans (P.antitone_targetCurrentMass n ζ hkj)⟩
    exact Nat.lt_of_succ_le ((Finset.card_range _).symm.trans_le (Finset.card_le_card hin))

theorem targetHitSuccess_iff (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    P.targetHitSuccess H b n ζ = true ↔
      ∃ k ≤ completed n H, P.targetCurrentMass n ζ k < r b := by
  rw [targetHitSuccess, decide_eq_true_iff]
  exact ⟨fun h => ⟨_,le_rfl,h⟩,fun ⟨_,hk,h⟩ =>
    (P.antitone_targetCurrentMass n ζ hk).trans_lt h⟩

/-- The count includes all failures before the cap. The last permitted
event can be the first success. On a miss it is the fallback index. -/
theorem targetHit_first (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) :
    let j := P.targetHit H b n ζ
    j ≤ completed n H ∧
    (∀ k < j, r b ≤ P.targetCurrentMass n ζ k) ∧
    (P.targetHitSuccess H b n ζ = true ↔ P.targetCurrentMass n ζ j < r b) ∧
    (P.targetHitSuccess H b n ζ = false →
      j = completed n H ∧ ∀ k ≤ completed n H, r b ≤ P.targetCurrentMass n ζ k) := by
  intro j
  have hj := P.targetHit_le H b n ζ
  have hc (hlt : j < completed n H) : P.targetCurrentMass n ζ j < r b :=
    lt_of_not_ge fun h => (lt_irrefl j) ((P.lt_targetHit_iff H b n ζ j).mpr ⟨hlt,h⟩)
  refine ⟨hj,fun k hk => ((P.lt_targetHit_iff H b n ζ k).mp hk).2,?_,?_⟩
  · rw [targetHitSuccess,decide_eq_true_iff]
    refine ⟨fun h => ?_,fun h => (P.antitone_targetCurrentMass n ζ hj).trans_lt h⟩
    rcases hj.eq_or_lt with he|hlt
    · exact (show j = completed n H from he).symm ▸ h
    · exact hc hlt
  · intro h
    rw [targetHitSuccess,decide_eq_false_iff_not,not_lt] at h
    have hm k (hk : k ≤ completed n H) := h.trans (P.antitone_targetCurrentMass n ζ hk)
    exact ⟨hj.eq_or_lt.resolve_right (fun hlt => (hc hlt).not_ge (hm _ hj)),hm⟩

end ParticleReview.Conull.Presentation
