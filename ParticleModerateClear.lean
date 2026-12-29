module

public import ParticleModerateClearBound
public import ParticleUncappedLaw
import RefreshGaussianRows
import CutoffDynamics

/-! # Strict clearance almost surely on every Gaussian row

Exhaust the initial maximum mass by outer ranks increasing to one.
The compact-interval occupation bound excludes perpetual nonclearance
on each such event. A second countable intersection gives almost sure
convergence to zero, hence clearance of all positive cuts simultaneously. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d)

private theorem clearance_below (n : ℕ) {u a : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, currentMass M n ω 0 < u →
      ∃ j, currentMass M n ω j < a := by
  let μ := runLaw M.toSamplerData n
  let A := {ω | ¬(currentMass M n ω 0 < u → ∃ j, currentMass M n ω j < a)}
  have sub (j : ℕ) : A ⊆ {ω | currentMass M n ω j ∈ Ico a u} := by
    intro ω hω
    obtain ⟨h₀,h⟩ := not_imp.mp hω
    exact ⟨le_of_not_gt fun hj => h ⟨j,hj⟩,
      (antitone_currentMass M n ω (Nat.zero_le j)).trans_lt h₀⟩
  obtain ⟨c,hc,h⟩ := gaussian_clearance_bound M hu
  rw [ae_iff,← measureReal_eq_zero_iff]
  change μ.real A = 0
  by_contra hn
  have hp : 0 < c * a * μ.real A :=
    mul_pos (mul_pos hc ha) (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
  obtain ⟨k,hk⟩ := exists_nat_gt (population n / (c*a*μ.real A))
  apply ((div_lt_iff₀ hp).mp hk).not_ge
  have hs := (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.range k) fun j _ => measureReal_mono (μ := μ) (sub j))
    (mul_nonneg hc.le ha.le)).trans (h ha n k)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm] at hs
  exact hs

private theorem clearance_positive (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∃ j, currentMass M n ω j < a := by
  let u (i : ℕ) := 1 - 1 / ((i : ℝ) + 2)
  have hu (i) : u i ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])),
      sub_lt_self _ (by positivity)⟩
  filter_upwards [ae_all_iff.mpr fun i => clearance_below M n (hu i) ha] with ω hω
  have hx : currentMass M n ω 0 < 1 := by
    rw [← RefreshSchedule.gaussian_currentMass,← RefreshSchedule.mass_deleted_succ]
    exact M.mass_lt_one _
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
  apply hω i
  exact lt_sub_comm.mp ((one_div_le_one_div_of_le (by positivity)
    (by linarith : (i : ℝ) + 1 ≤ i + 2)).trans_lt hi)

/-- No population limit is required. On almost every stream of this row,
the maximum live rank decreases to zero. -/
theorem gaussian_currentMass_tendsto_zero (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, Tendsto (currentMass M n ω) atTop (𝓝 0) := by
  have h (i : ℕ) := clearance_positive M n (show 0 < 1 / ((i : ℝ) + 1) by positivity)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun j =>
    hx.trans_le (currentMass_bounds M n ω j).1,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt hx
  obtain ⟨j,hj⟩ := hω i
  filter_upwards [eventually_ge_atTop j] with k hk
  exact (antitone_currentMass M n ω hk).trans_lt (hj.trans hi)

/-- Each nonnegative log level clears strictly almost surely. -/
theorem gaussian_clearance_ae {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∃ j, currentMass M n ω j < r b := by
  have ha : r b ∈ Ioc (0 : ℝ) 1 := ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)⟩
  exact clearance_positive M n ha.1

/-- The joint weak law for uncapped Gaussian reports, including event times
at the actual first strict hit. -/
theorem gaussian_uncappedWeak {p : ℕ} {H : ℝ} (hH : 0 ≤ H) (Q : Fin p → Report d H) :
    let S := RefreshSchedule.gaussian M
    (∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (Q i).time ∧ (∀ k < j, r (Q i).time ≤ S.currentMass n ω k) ∧
        uncappedStatistic S (Q i) n ω = j / population n) ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => uncappedValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) := by
  apply uncappedWeak (.gaussian M) (RefreshSchedule.gaussian_reversible M) hH Q
  intro i _ n
  simp_rw [RefreshSchedule.gaussian_currentMass]
  exact gaussian_clearance_ae M (Q i).time.2.1 n

end ParticleReview.Moderate
