module

public import ParticleUncappedMoments
public import ParticleReportTransfer
import ParticleAdaptiveRawTransfer

/-! # A3. Joint laws for the first strict hit without a cap

The bounded outputs use the whole row law, with zero on an infinite
search. Actual event times have a separate weak theorem that requires
almost sure clearance in every row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- All fixed mixed moments for any finite list of survival probabilities,
live means and weighted live means. Fixed ordinary records and completed
totals can also appear. H only bounds the levels in this comparison. -/
theorem uncappedJointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hbounded : ∀ i, (Q i).kind ≠ .threshold 0) :
    let G := multivariateGaussian 0 (reportCov S Q)
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => uncappedValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ω => ∏ a, uncappedValue S (Q (j a)) n ω) (runLaw M.toSamplerData n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ω, ∏ a, uncappedValue S (Q (j a)) n ω ∂runLaw M.toSamplerData n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (uncappedStatistic S (Q i) n) 2 (runLaw M.toSamplerData n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, uncappedStatistic S (Q i) n ω ∂runLaw M.toSamplerData n) - target M (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (uncappedStatistic S (Q i) n)
      (uncappedStatistic S (Q j) n) (runLaw M.toSamplerData n))
      atTop (𝓝 (reportCov S Q i j))) := by
  obtain ⟨hs,hw,hm,hl⟩ := jointCLT_of_rowL2 S hrev hH Q
    (fun n ω i => uncappedStatistic S (Q i) n ω)
    (fun n i => measurable_uncappedValue S (Q i) n)
    (fun i => uncapped_rowL2 S hrev (Q i) (hbounded i))
    (fun i => uncappedValue_moments S hrev (Q i) (hbounded i))
  exact ⟨hs,hw,hm.mixed,hl.memLp,hl.bias,hl.covariance⟩

private def reportMiss (q : Report d H) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | (∃ i, q.kind = .threshold i) ∧ r q.time ≤ S.currentMass n ω (completed n H)}

private theorem reportMiss_tendsto (hrev : S.Reversible) (q : Report d H) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (reportMiss S q n))
      atTop (𝓝 0) := by
  by_cases hk : ∃ i, q.kind = .threshold i
  · obtain ⟨i,hi⟩ := hk
    obtain ⟨C,_,hC⟩ := hit_failure_bound S hrev q.time.2.1 (q.interior i hi) 1 (by decide)
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun _ => measureReal_nonneg) ?_
      ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)
    intro n
    have h := hC n
    rw [pow_one] at h
    exact (measureReal_mono (fun _ hm => hm.2)).trans h
  · simp [reportMiss,hk]

/-- The finiteness hypothesis refers only to event-time entries. It
identifies their actual first qualifying indices almost surely. No
integrability of those indices is needed or asserted. -/
theorem uncappedWeak (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hfinite : ∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (Q i).time) :
    (∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (Q i).time ∧ (∀ k < j, r (Q i).time ≤ S.currentMass n ω k) ∧
        uncappedStatistic S (Q i) n ω = j / population n) ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => uncappedValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) := by
  constructor
  · intro i hi n
    filter_upwards [hfinite i hi n] with ω hω
    obtain ⟨j,hj,hs,he⟩ := firstStrictValue_first n (Q i).time (S.currentMass n ω)
      (fun j => S.liveMean n ω j (Q i).mark) 0 hω
    refine ⟨j,hj,hs,?_⟩
    rw [uncappedStatistic,hi]
    exact he
  let B := fun n => ⋃ i, reportMiss S (Q i) n
  have hm (n) : MeasurableSet (B n) := MeasurableSet.iUnion fun _ =>
    (MeasurableSet.const _).inter (measurableSet_le measurable_const
      (S.measurable_currentMass n _))
  have ht : Tendsto (fun n => (runLaw M.toSamplerData n).real (B n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_iUnion_fintype_le (fun i => reportMiss S (Q i) n)) ?_
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => reportMiss_tendsto S hrev (Q i))
  refine tendstoInDistribution_of_agreement (report_joint_clt S hrev hH Q).2.1
    (fun n => (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp
      (Measurable.of_eval fun i => measurable_uncappedValue S (Q i) n)) hm ht ?_
  intro n
  refine ae_of_all _ fun ω hω => congrArg (WithLp.toLp 2) (funext fun i => ?_)
  exact uncappedValue_agrees S (Q i) n ω fun j hj =>
    lt_of_not_ge fun h => hω (mem_iUnion.mpr ⟨i,⟨j,hj⟩,h⟩)

end ParticleReview
