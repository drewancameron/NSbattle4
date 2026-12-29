module

public import ParticleRandomRankStopped
public import ParticleRandomRankRun
public import ParticleConullPathHit

/-! # Earlier deletions and the current live score

The selected label has maximal rank even on a tie. The maximum can only
decrease, so every earlier deletion has score at most every current
live score on the event that every label stays in the good set. This
event has probability one. The width sum bounds the dead contribution
simultaneously at every index. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview

namespace Conull.Presentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
  (P : Presentation S E)

theorem rank_le_victim {n : ℕ} (X : Label n → E) (o : OrderCode n) (i : Label n) :
    P.rank (X i) ≤ P.rank (X (P.victim X o)) := by
  classical
  let σ := decodeOrder n o
  let f := fun i => P.likelihood (X (σ i))
  let ties := Finset.univ.filter (fun i => f i = Finset.univ.inf' Finset.univ_nonempty f)
  have hne : ties.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  have hmin : f (ties.min' hne) = Finset.univ.inf' Finset.univ_nonempty f :=
    (Finset.mem_filter.mp (Finset.min'_mem ties hne)).2
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact (sub_le_sub_iff_left (1 : ℝ)).mp (hmin.trans_le (Finset.inf'_le f (Finset.mem_univ j)))

theorem rank_targetDeleted_succ (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) :
    P.rank (P.targetDeleted n ζ (k+1)) = P.targetCurrentMass n ζ k :=
  le_antisymm
    (Finset.le_sup' (fun i => P.rank (P.targetLive n ζ k i))
      (Finset.mem_univ (P.victim (P.targetLive n ζ k) (ζ.2 k).1)))
    (Finset.sup'_le _ _ fun i _ => P.rank_le_victim _ (ζ.2 k).1 i)

end Conull.Presentation

namespace RandomRank
open Conull
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} {L : E → ℝ}

theorem unitBound (hp : ∀ x, 0 < L x) (hb : ∀ x, L x ≤ 1) :
    ∃ C : ℝ, ∀ x, |L x| ≤ C :=
  ⟨1, fun x => (abs_of_pos (hp x)).trans_le (hb x)⟩

variable [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  (P : Presentation S (E × ℝ)) {K : Fin M.T → Kernel (E × ℝ) (E × ℝ)}

/-- Simultaneous over all live labels and all previous deletions.
No positive lower bound or continuity in rank is required of the score. -/
theorem deleted_le_live_ae (hL : Measurable L)
    (h : P.Realizes (μ.prod unitDraw) (rank μ L) K)
    (hinv : ∀ i, (K i).Invariant (μ.prod unitDraw)) (n : ℕ) :
    ∀ᵐ ζ ∂P.targetLaw n, ∀ j k : ℕ, j ≤ k → ∀ i,
      L (P.targetDeleted n ζ (j+1)).1 ≤ L (P.targetLive n ζ k i).1 := by
  have ha := P.simRun_in h hinv P.measurable_draw h.2.2 (ae_good μ hL) n
  rw [P.simLive_draw] at ha
  filter_upwards [ha] with ζ hz
  intro j k hj i
  have hd : P.targetDeleted n ζ (j+1) ∈ good μ L :=
    (hz j (P.victim (P.targetLive n ζ j) (ζ.2 j).1)).1
  have hr : P.rank (P.targetLive n ζ k i) ≤ P.rank (P.targetDeleted n ζ (j+1)) := by
    rw [P.rank_targetDeleted_succ]
    exact (Finset.le_sup' (fun a => P.rank (P.targetLive n ζ k a)) (Finset.mem_univ i)).trans
      (P.antitone_targetCurrentMass n ζ hj)
  rw [h.2.1] at hr
  exact le_of_not_gt fun hlt => hr.not_gt (rank_lt_of_score_lt μ hL hd (hz k i).1 hlt)

theorem dead_le_ae (hL : Measurable L) (hp : ∀ x, 0 < L x) (hb : ∀ x, L x ≤ 1)
    (h : P.Realizes (μ.prod unitDraw) (rank μ L) K)
    (hinv : ∀ i, (K i).Invariant (μ.prod unitDraw)) (n : ℕ) :
    let g := scorePayoff P hL hp (unitBound hp hb)
    ∀ᵐ ζ ∂P.targetLaw n, ∀ k, g.dead n ζ k ≤
      (1 - remainingWeight n k) * P.targetLiveMean n ζ k g.value := by
  intro g
  filter_upwards [deleted_le_live_ae P hL h hinv n] with ζ hz
  intro k
  rw [Payoff.dead, ← sum_eventWeight, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (eventWeight_succ_pos n j).le
  rw [Presentation.targetLiveMean, le_div_iff₀ (by unfold population; positivity)]
  calc
    _ = ∑ _ : Label n, g.value (P.targetDeleted n ζ (j+1)) := by
      simp [Label, population, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hz j k (Finset.mem_range.mp hj).le i

end RandomRank
end ParticleReview
