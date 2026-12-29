module

public import ParticleGrowingRecordPath

/-! # An unbounded batch size in the record path theorem

Choose one plus the integer fourth root of the row index. The first
row has two particles and one deletion. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing

def fourthRoot (n : ℕ) : Width n :=
  ⟨n.sqrt.sqrt, Nat.lt_succ_of_le ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self n))⟩

theorem fourthRoot_grows : Tendsto (fun n => width (fourthRoot n)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b*b*(b*b))] with n hn
  exact Nat.le_succ_of_le (Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn))

theorem fourthRoot_subcritical :
    Tendsto (fun n => (width (fourthRoot n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0) := by
  have h₁ := Real.tendsto_sqrt_atTop.comp population_tendsto
  have h₂ := Real.tendsto_sqrt_atTop.comp h₁
  have hs (m : ℕ) : (m.sqrt : ℝ) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le m)
  have h := (h₂.const_div_atTop 1).add (h₁.const_div_atTop 1)
  rw [add_zero] at h
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
  have hN : 0 < population n := by unfold population; positivity
  have hu := Real.sqrt_pos.mpr hN
  have hv := Real.sqrt_pos.mpr hu
  have hi : (n.sqrt.sqrt : ℝ) ≤ Real.sqrt (Real.sqrt (population n)) :=
    (hs _).trans (Real.sqrt_le_sqrt ((hs _).trans
      (Real.sqrt_le_sqrt (by unfold population; linarith))))
  simp only [Function.comp_apply, width, fourthRoot, Nat.cast_add, Nat.cast_one, add_div]
  apply add_le_add_left
  rw [div_le_div_iff₀ hu hv, one_mul]
  exact (mul_le_mul_of_nonneg_right hi hv.le).trans_eq (Real.mul_self_sqrt hu.le)

/-- The same Gaussian evaluations as for a single death, even though
the number of children drawn from each frozen pool tends to infinity. -/
theorem fourthRoot_recordPath_clt {d a : ℕ} {M : Model d} (S : RefreshSchedule M)
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
        fixedRecordPath S (fourthRoot n) (H := H) (f i) ω)) atTop id
        (fun n => runLaw M (fourthRoot n)) Q.toMeasure ∧
      ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
        (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (S.xiCovMatrix t (f ∘ i)) :=
  fixedRecordPath_clt S hrev fourthRoot fourthRoot_subcritical hH f hf bf

end ParticleReview.Growing
