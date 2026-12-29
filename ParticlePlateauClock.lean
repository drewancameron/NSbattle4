module

public import ParticlePlateauCovariance
public import ParticlePlateauPayoffCov

/-! # Joint clock formula for a finite prior

The strict-cut expansion is exact on every row, including on misses.
Only the nonzero jump times need be interior to replace the two completed
cut totals in a covariance by the corresponding survival reports. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d a : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights (m+1)) (P : RankPresentation S (Fin (m+1) × U))
  {H : ℝ} (hH : 0 ≤ H)

/-- A pathwise identity of centered observations before any limit. -/
theorem error_by_cuts (hp : P.prior = w.prior) (hm : P.mass = w.rank)
    (g : Fin (m+1) → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    reportValue S ((payoffReport hH g).lift P) n ω =
      ∑ j, jump g j * reportValue S (cutReport M hH (w.edgeTime j)) n ω := by
  rw [← targetValue_inputs, targetValue, w.payoff_centre_eq P hp]
  change Real.sqrt (population n) *
    (P.targetTotalAt H (fun x => g x.1) n (P.inputs n ω) - _) = _
  rw [w.payoff_total_cuts P hm, w.payoff_centre, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cutReport_value S hH (w.edgeTime_pos j).le, P.targetTotalAt_inputs]
  simp only [Function.comp_def, P.mass_encode, w.r_edgeTime]
  unfold cutTest
  ring

/-- The two slots can have different signed jumps and different ties. -/
def jumpCov (w : Weights (m+1)) (S : RefreshSchedule M)
    (g f : Fin (m+1) → ℝ) : ℝ :=
  ∑ i, ∑ j, jump g i * jump f j * survivalCov S (w.edgeTime i) (w.edgeTime j)

theorem evidenceCov_clocks (T : Fin M.T → w.Transition) (hrev : S.Reversible)
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel)) (hm : P.mass = w.rank)
    (g : Fin a → Fin (m+1) → ℝ) (u v : Fin a)
    (hu : ∀ i, jump (g u) i ≠ 0 → w.edgeTime i < H)
    (hv : ∀ j, jump (g v) j ≠ 0 → w.edgeTime j < H) :
    w.evidenceCov P T hH g u v = w.jumpCov S (g u) (g v) := by
  let Q := fun i => payoffReport hH (g i)
  have hs (i) : (Q i).Supported P := fun e => nomatch e
  have he (i) (z : Report d H) :=
    reportEntry_sum S hrev ((Q i).lift P) z (fun j => cutReport M hH (w.edgeTime j))
      (jump (g i)) (w.error_by_cuts P hH h.1 hm (g i))
  unfold evidenceCov jumpCov
  rw [targetReportCov_eq P h Q hs, reportCov_apply, he u]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reportEntry_comm, he v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : jump (g u) i = 0
  · simp [hi]
  by_cases hj : jump (g v) j = 0
  · simp [hj]
  rw [reportEntry_comm, cutReport_cov S hrev hH
    ⟨(w.edgeTime_pos i).le, hu i hi⟩ ⟨(w.edgeTime_pos j).le, hv j hj⟩, mul_assoc]

end ParticleReview.Plateau.Weights
