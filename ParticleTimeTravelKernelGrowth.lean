module

public import ParticleTimeTravelKernel
import all KernelComparison
import MassGeometry

/-! # Strict improvements under the deletion cutoff

The first step may be required to reach an additional score target.
Thereafter only strict improvements are used. Every step stays strictly
above the deletion level, even when the initial seed ties that level.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x z : Point d} {A B : Set (Point d)} {α b : ℝ}

theorem time_travel_accept_step (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcut : ∀ y ∈ A, M.likelihood z < M.likelihood y) (x : Point d) (j : ℕ)
    (hnext : ∀ y ∈ A,
      b ≤ (attemptTest M (M.mass z))^[j] (B.indicator (fun _ => 1)) y) :
    b * timeTravelAccept M x A ≤
      (attemptTest M (M.mass z))^[j+1] (B.indicator (fun _ => 1)) x := by
  let r := M.mass z
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hB
  have bf (y) : |f y| ≤ 1 := by by_cases h : y ∈ B <;> simp [f,h]
  have hn (k : ℕ) : 0 ≤ (attemptTest M r)^[k] f := by
    induction k with
    | zero => exact fun y => indicator_nonneg (fun _ _ => zero_le_one) y
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact attemptTest_nonneg M r ih
  let g := (attemptTest M r)^[j] f
  have hg : 0 ≤ g := hn j
  have hi := integrable_attemptPayoff M r (measurable_iterate_attemptTest M r j hf)
    (abs_iterate_attemptTest_le M r j bf) x
  rw [timeTravelAccept,← integral_const_mul,Function.iterate_succ_apply',attemptTest_eq_integral]
  refine integral_mono ((integrable_timeTravelAccept M x hA).const_mul b) hi ?_
  intro e
  change b * A.indicator (massAcceptance M 1 x) (x+e) ≤
    massAcceptance M r x (x+e) * g (x+e) + (1-massAcceptance M r x (x+e))*g x
  have ha := massAcceptance_mem_Icc M r x (x+e)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr ha.2) (hg x))
  by_cases he : x+e ∈ A
  · have hm : M.mass (x+e) < r := (M.likelihood_lt_iff_mass_lt z _).mp (hcut _ he)
    have heq : massAcceptance M 1 x (x+e) = massAcceptance M r x (x+e) := by
      simp [massAcceptance,hm,M.mass_lt_one]
    rw [indicator_of_mem he,heq,mul_comm]
    exact mul_le_mul_of_nonneg_left (hnext _ he) ha.1
  rw [indicator_of_notMem he,mul_zero]
  exact mul_nonneg ha.1 (hg _)

private theorem travel_continue (hα : 0 ≤ α) (hA : MeasurableSet A) (j : ℕ)
    (x : Point d) (hz : M.likelihood z ≤ M.likelihood x) (hx : x ∈ timeTravelH M α j)
    (hgoal : ∀ y, M.likelihood x ≤ M.likelihood y → y ∈ A) :
    α^j ≤ (attemptTest M (M.mass z))^[j] (A.indicator (fun _ => 1)) x := by
  induction j generalizing x with
  | zero =>
    rw [pow_zero,Function.iterate_zero_apply,indicator_of_mem (hgoal _ le_rfl)]
  | succ j ih =>
    have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
    have hS : MeasurableSet {y | M.likelihood x < M.likelihood y ∧ y ∈ timeTravelH M α j} :=
      (measurableSet_lt measurable_const hL).inter (measurableSet_timeTravelH M α j)
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_left (timeTravelH_step M hx) (pow_nonneg hα j)).trans ?_
    exact time_travel_accept_step M hS hA (fun _ hy => hz.trans_lt hy.1) x j
      (b := α^j) (fun y hy => ih y (hz.trans hy.1.le) hy.2
        (fun w hw => hgoal w (hy.1.le.trans hw)))

/-- A first move into B followed by improving moves. The condition on B
ensures every later intermediate point belongs to the prescribed goal A. -/
theorem time_travel_kernel_start (hα : 0 ≤ α) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hcut : ∀ y ∈ B, M.likelihood z < M.likelihood y)
    (hH : ∀ y ∈ B, y ∈ timeTravelH M α (M.T-1))
    (hgoal : ∀ y ∈ B, ∀ w, M.likelihood y ≤ M.likelihood w → w ∈ A) (x : Point d) :
    α^(M.T-1) * timeTravelAccept M x B ≤
      replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x := by
  have h := time_travel_accept_step M hB hA hcut x (M.T-1) (b := α^(M.T-1))
    (fun y hy => travel_continue M hα hA _ y (hcut y hy).le (hH y hy) (hgoal y hy))
  rw [Nat.sub_add_cancel M.T_pos] at h
  exact h

/-- Every surviving seed in H_T has the full improvement bound. -/
theorem time_travel_kernel_growth (hα : 0 ≤ α) (hz : M.likelihood z ≤ M.likelihood x)
    (hx : x ∈ timeTravelH M α M.T) (hA : MeasurableSet A)
    (hgoal : ∀ y, M.likelihood x < M.likelihood y → y ∈ A) :
    α^M.T ≤ replacementTest M (M.mass z) (A.indicator (fun _ => 1)) x := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hB : MeasurableSet {y | M.likelihood x < M.likelihood y ∧
      y ∈ timeTravelH M α (M.T-1)} :=
    (measurableSet_lt measurable_const hL).inter (measurableSet_timeTravelH M α _)
  have hx' : x ∈ timeTravelH M α (M.T-1+1) := by rwa [Nat.sub_add_cancel M.T_pos]
  refine le_trans ?_ (time_travel_kernel_start M hα hA hB (fun _ hy => hz.trans_lt hy.1)
    (fun _ hy => hy.2) (fun _ hy w hw => hgoal w (hy.1.trans_le hw)) x)
  exact le_trans (le_of_eq (by rw [← pow_succ,Nat.sub_add_cancel M.T_pos]))
    (mul_le_mul_of_nonneg_left (timeTravelH_step M hx') (pow_nonneg hα (M.T-1)))

end ParticleReview.Shrinking
