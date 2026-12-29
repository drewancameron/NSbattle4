module

public import ParticleHorizonPath

/-! # One diverging interval for a finite vector of scheduled paths

Choose the list and the cap for each integer horizon first. The same
window works for every integer horizon in it, every pair of real
observation times and every fixed positive integer supremum moment.
The speed at which the window grows is not specified.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) (F : Fin a → PathTest d)

/-- Gaussian approximation on every integer interval [0,j] inside
[0,b n]. At cap H j, only level reports search past j. The covariance
function of the comparison laws is independent of j. -/
theorem growingPathCLT (hrev : S.Reversible) {H : ℕ → ℝ} (hH : ∀ j : ℕ, (j:ℝ) < H j) :
    ∃ (Q : ∀ j : ℕ, ProbabilityMeasure (LimitPaths (j:ℝ) (Fin a))) (b : ℕ → ℕ),
      (∀ j : ℕ, ScheduledPathCLT M j (jointPathValue S F (H j)) (jointPathCov S F) (Q j)) ∧
      Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ᶠ n in atTop, ∀ j ≤ b n,
        PathAccuracy M j (jointPathValue S F (H j)) (jointPathCov S F)
          (Q j) n (b n) (1 / (b n + 1 : ℝ)) := by
  choose Q hQ using fun j => jointPathCLT S F hrev (Nat.cast_nonneg _) (hH j)
  let A (m n : ℕ) := ∀ j ≤ m, PathAccuracy M j (jointPathValue S F (H j)) (jointPathCov S F)
    (Q j) n m (1 / (m+1:ℝ))
  have ha (m) : ∀ᶠ n in atTop, A m n := by
    have hh : ∀ᶠ n in atTop, ∀ j ∈ Iic m, PathAccuracy M j (jointPathValue S F (H j))
        (jointPathCov S F) (Q j) n m (1 / (m+1:ℝ)) :=
      (eventually_all_finite (finite_Iic m)).mpr fun j _ =>
        pathAccuracy_eventually (jointPathInput S F hrev (Nat.cast_nonneg _) (hH j)).1
          (hQ j) m (by positivity)
    exact hh
  choose N hN using fun m => eventually_atTop.1 (ha m)
  let b n := Nat.findGreatest (fun m => N m ≤ n) n
  refine ⟨Q,b,hQ,fun _ _ hmn => Nat.findGreatest_mono (fun _ h => h.trans hmn) hmn,?_,?_⟩
  · refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN (b n) n (Nat.findGreatest_spec (P := fun i => N i ≤ n) (Nat.zero_le n) hn)

/-- In particular the path-law distance and L² interpolation error go
to zero for every deterministic integer sequence in one common window.
The law may vary with the horizon, even if the horizon diverges. -/
theorem growingPath_distance (hrev : S.Reversible) {H : ℕ → ℝ} (hH : ∀ j : ℕ, (j:ℝ) < H j) :
    ∃ (Q : ∀ j : ℕ, ProbabilityMeasure (LimitPaths (j:ℝ) (Fin a))) (b : ℕ → ℕ),
      (∀ j : ℕ, ScheduledPathCLT M j (jointPathValue S F (H j)) (jointPathCov S F) (Q j)) ∧
      Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ J : ℕ → ℕ, (∀ᶠ n in atTop, J n ≤ b n) →
        Tendsto (fun n => polygonDistance M (J n) (jointPathValue S F (H (J n)))
          (Q (J n)) n) atTop (𝓝 0) ∧
        RowL2 M (fun n ω =>
          let W := jointPathValue S F (H (J n)) n ω
          pathSup (J n) (W - polygon (J n) (n+2) W)) := by
  obtain ⟨Q,b,hQ,hb,ht,he⟩ := growingPathCLT S F hrev hH
  have hr : Tendsto (fun n => 1 / (b n+1:ℝ)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop (1:ℝ) (tendsto_natCast_atTop_atTop.comp ht)).const_div_atTop 1
  refine ⟨Q,b,hQ,hb,ht,fun J hJ => ⟨?_,fun n => ?_,?_⟩⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hr
    filter_upwards [he,hJ] with n hn hj using (hn _ hj).law.le
  · exact (jointPathInput S F hrev (Nat.cast_nonneg _) (hH (J n))).1.error.2.1 n
  · apply squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) _ hr
    filter_upwards [he,hJ] with n hn hj using (hn _ hj).gap.le

end ParticleReview.Shrinking
