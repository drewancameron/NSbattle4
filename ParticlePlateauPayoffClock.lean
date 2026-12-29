module

public import ParticlePlateauPayoffRank
public import ParticlePlateauPayoffTotal

/-! # Signed finite-state quadrature in terms of simultaneous strict hits

The underlying trajectory is shared by all cuts. Only nonzero signed jumps
require clearance. A fixed margin between their times and the cap gives
arbitrary polynomial decay of the probability that the identity fails. -/

@[expose] public section
noncomputable section
open Set MeasureTheory NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights (m+1)) (P : RankPresentation S (Fin (m+1) × U))

/-- Exact even on misses, with each cut retaining its own terminal live mean. -/
theorem payoff_total_cuts (hmass : P.mass = w.rank) (g : Fin (m+1) → ℝ)
    (H : ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M (Fin (m+1) × U) n) :
    P.targetTotalAt H (fun x => g x.1) n ζ = g (Fin.last m) +
      ∑ j, jump g j * P.targetTotalAt H
        (fun x => if P.mass x < r (w.edgeTime j) then 1 else 0) n ζ := by
  let f (j : Fin m) (x : Fin (m+1) × U) := if P.mass x < r (w.edgeTime j) then (1 : ℝ) else 0
  have he : (fun x : Fin (m+1) × U => g x.1) =
      (fun _ => g (Fin.last m)) + ∑ j, jump g j • f j := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, hmass, w.r_edgeTime]
    exact w.payoff_decomposition g x
  change P.targetTotalLinear H n ζ (fun x => g x.1) = _
  rw [he, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact congrArg (· + _) (P.targetTotalAt_const H (g (Fin.last m)) n ζ)

/-- Exponential weights at the live indices of the joint capped clocks. -/
def clockPayoff (g : Fin (m+1) → ℝ) (H : ℝ) (n : ℕ)
    (ζ : RankPresentation.TargetNoise M (Fin (m+1) × U) n) : ℝ :=
  g (Fin.last m) + ∑ j, jump g j * remainingWeight n (P.targetHit H (w.edgeTime j) n ζ)

/-- Clearing at the cap counts as success. Payoff ties impose no condition. -/
theorem payoff_total_eq_clocks (hmass : P.mass = w.rank) (g : Fin (m+1) → ℝ)
    (H : ℝ) (n : ℕ) (ζ : RankPresentation.TargetNoise M (Fin (m+1) × U) n)
    (hs : ∀ j, jump g j ≠ 0 → P.targetHitSuccess H (w.edgeTime j) n ζ = true) :
    P.targetTotalAt H (fun x => g x.1) n ζ = w.clockPayoff P g H n ζ := by
  rw [w.payoff_total_cuts P hmass, clockPayoff]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : jump g j = 0
  · simp [hj]
  · rw [P.targetTotalAt_strict_cut H _ n ζ (hs j hj)]

/-- The error event is contained in a simultaneous failure event for the
target sampler. In particular the bound needs no irreducibility assumption. -/
theorem payoff_clock_failure_bound (hmass : P.mass = w.rank) (hrev : S.Reversible)
    (g : Fin (m+1) → ℝ) {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (hg : ∀ j, jump g j ≠ 0 → w.edgeTime j ≤ B) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | P.targetTotalAt H (fun x => g x.1) n ζ ≠
        w.clockPayoff P g H n ζ} ≤ C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := P.target_simultaneous_failure_bound hrev hB hH p hp
  refine ⟨C,hC,fun n => le_trans (measureReal_mono ?_) (h n)⟩
  intro ζ hζ
  by_contra hs
  apply hζ
  refine w.payoff_total_eq_clocks P hmass g H n ζ fun j hj => ?_
  exact Bool.eq_true_of_not_eq_false fun hf =>
    hs ⟨_, ⟨(w.edgeTime_pos j).le, hg j hj⟩, hf⟩

end ParticleReview.Plateau.Weights
