module

public import ParticleOccupancyContinue
public import ParticleModerateModeMissSurvival
import BirthMartingale

/-! # Avoiding a small set through a fixed multiple of the population

Let `A n` be deterministic Borel sets inside the strict cut at `r 1`
whose prior mass is `o(1/N)`. For every fixed `J`, the probability
that some live label through `N * J` completed events lies in `A n`
tends to zero. The event refers to the whole history from
initialization, so a visit followed by deletion counts as a visit.
Sets of prior mass zero are included. The proof uses the exponential
lower bound `gaussian_mode_survival` with exponent
`2 * (N + C * k) * prior (A n) ≤ 2 * (1 + C * J) * (N * prior (A n))`. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Avoidance through a fixed index is an event of the ambient
σ-algebra. -/
theorem measurableSet_occupancyMissed (M : Model d) {A : Set (Point d)}
    (hA : MeasurableSet A) (n k : ℕ) : MeasurableSet (occupancyMissed M A n k) :=
  ((deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)) _ (measurable_occupancyMissed M hA n k)

/-- The number of events completed by integer time `J` is at most
`N * J`. -/
theorem completed_nat_le (n J : ℕ) : (completed n (J : ℝ) : ℝ) ≤ population n * J := by
  have hN : (0:ℝ) ≤ population n := by
    unfold population
    positivity
  exact Nat.floor_le (mul_nonneg hN J.cast_nonneg)

/-- Explicit bound for one row. With `C` from `gaussian_mode_survival`,
the probability of any visit to `S` through `completed n J` is at most
`1 - exp (-2 * (1 + C * J) * (N * prior S))`. -/
theorem band_miss_prefix_bound (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n J : ℕ) {S : Set (Point d)}, MeasurableSet S →
      (∀ x ∈ S, M.mass x < r 1) → M.prior.real S ≤ 1/2 → C * M.prior.real S ≤ 1/2 →
      (runLaw M.toSamplerData n).real (occupancyMissed M S n (completed n J))ᶜ ≤
        1 - exp (-2 * (1 + C * J) * (population n * M.prior.real S)) := by
  obtain ⟨C,hC,hsurv⟩ := gaussian_mode_survival M
  refine ⟨C,hC,?_⟩
  intro n J S hS hs h2 h3
  rw [probReal_compl_eq_one_sub (measurableSet_occupancyMissed M hS n _)]
  have hb := hsurv n (completed n J) hS hs h2 h3
  change _ ≤ (runLaw M.toSamplerData n).real (occupancyMissed M S n (completed n J)) at hb
  have h0 : 0 ≤ M.prior.real S := measureReal_nonneg
  have hk := completed_nat_le n J
  have he : exp (-2 * (1 + C * J) * (population n * M.prior.real S)) ≤
      exp (-2 * (population n + C * completed n J) * M.prior.real S) := by
    apply exp_le_exp.mpr
    have hm := mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hk)) h0
    linarith only [hm]
  linarith only [hb,he]

/-- General small-set prefix avoidance. If `N * prior (A n) → 0` and
the sets eventually lie inside the strict cut at `r 1`, then for every
fixed `J` the probability that some live label through `completed n J`
lies in `A n` tends to zero. -/
theorem band_miss_prefix (M : Model d) {A : ℕ → Set (Point d)}
    (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < r 1)
    (hp : Tendsto (fun n => population n * M.prior.real (A n)) atTop (𝓝 0)) (J : ℕ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      (occupancyMissed M (A n) n (completed n J))ᶜ) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := band_miss_prefix_bound M
  have hpop (n : ℕ) : 1 ≤ population n := by
    unfold population
    have : (0:ℝ) ≤ n := n.cast_nonneg
    linarith only [this]
  have hpz : Tendsto (fun n => M.prior.real (A n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => le_mul_of_one_le_left measureReal_nonneg (hpop n)) hp
  have hhalf : ∀ᶠ n in atTop, M.prior.real (A n) ≤ 1/2 :=
    hpz.eventually_le_const (by norm_num)
  have hC2 : ∀ᶠ n in atTop, C * M.prior.real (A n) ≤ 1/2 := by
    have h := hpz.const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const (by norm_num)
  have hlim : Tendsto (fun n => 1 - exp (-2 * (1 + C * J) *
      (population n * M.prior.real (A n)))) atTop (𝓝 0) := by
    have h := (continuous_exp.tendsto _).comp (hp.const_mul (-2 * (1 + C * J)))
    rw [mul_zero,exp_zero] at h
    simpa using h.const_sub 1
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hs,hhalf,hC2] with n h1 h2 h3
  exact hbound n J (hA n) h1 h2 h3

end ParticleReview.Shrinking
