module

public import ParticleHitBound
public import StoppingCrossing

/-! # Late live likelihoods under a fixed reversible schedule

At sufficiently small prior mass every likelihood is close to one.
A single fixed-horizon failure estimate therefore controls the entire
remaining trajectory, because the maximum live mass never increases. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

theorem likelihoodMass_zero (M : Model d) : M.likelihoodMass 0 = 1 := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  have he := M.likelihoodMass_mass x
  rw [(M.mass_eq_zero_iff x).mpr hx] at he
  rw [he, Model.likelihood, hx, zero_div, Real.zero_rpow M.b_pos.ne', neg_zero, Real.exp_zero]

/-- The cutoff depends only on the model and the desired precision. -/
theorem exists_likelihood_cut (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, M.mass x < r B → 1 - ε < M.likelihood x := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (M.continuous_likelihoodMass.continuousAt (x := 0)) ε hε
  obtain ⟨B,hB,hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hδ)).exists
  refine ⟨B,hB,fun x hx => ?_⟩
  have hd : dist (M.mass x) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ M.mass x from ENNReal.toReal_nonneg)]
    exact hx.trans hsmall
  have he := h hd
  rw [M.likelihoodMass_mass, likelihoodMass_zero, Real.dist_eq] at he
  linarith [(abs_lt.mp he).1]

variable (S : RefreshSchedule M)

/-- One successful cutoff controls every subsequent label on the same row. -/
theorem live_likelihood_of_cut {ε B : ℝ}
    (hcut : ∀ x, M.mass x < r B → 1 - ε < M.likelihood x)
    {n : ℕ} {ω : Noise M.toSamplerData n} {j k : ℕ}
    (hj : S.currentMass n ω j < r B) (hk : j ≤ k) (i : Label n) :
    1 - ε < M.likelihood (S.live n ω k i) :=
  hcut _ ((S.mass_live_le_currentMass n ω k i).trans_lt
    ((S.antitone_currentMass n ω hk).trans_lt hj))

theorem liveMean_likelihood_of_cut {ε B : ℝ}
    (hcut : ∀ x, M.mass x < r B → 1 - ε < M.likelihood x)
    {n : ℕ} {ω : Noise M.toSamplerData n} {j k : ℕ}
    (hj : S.currentMass n ω j < r B) (hk : j ≤ k) :
    1 - ε < S.liveMean n ω k M.likelihood := by
  apply (lt_div_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
  have h := live_likelihood_of_cut S hcut hj hk
  calc
    _ = ∑ _ : Label n, (1 - ε) := by simp [Label, mul_comm, sub_mul]
    _ < _ := Finset.sum_lt_sum (fun i _ => (h i).le) ⟨0, Finset.mem_univ _, h 0⟩

/-- One deterministic horizon works at every requested polynomial order.
There is no upper bound on the later indices in the event. -/
theorem liveMean_likelihood_tail (hrev : S.Reversible) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k, completed n H ≤ k ∧
        S.liveMean n ω k M.likelihood ≤ 1 - ε} ≤ C / (Real.sqrt (population n))^p := by
  obtain ⟨B,hB,hcut⟩ := exists_likelihood_cut M hε
  have hH : B < B + 1 := by linarith
  refine ⟨B + 1,hB.trans hH.le,fun p hp => ?_⟩
  obtain ⟨C,_,hc⟩ := hit_failure_bound S hrev hB hH p hp
  refine ⟨C,fun n => le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hc n)⟩
  rintro ω ⟨k,hk,hbad⟩
  exact le_of_not_gt fun hj => hbad.not_gt (liveMean_likelihood_of_cut S hcut hj hk)

end ParticleReview.Shrinking
