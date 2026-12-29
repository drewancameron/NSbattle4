module

public import ParticleMirrorUncapped
public import ParticleUncappedTime

/-! # Joint moments at the true first strict hit for rank reflection

With one attempt the reflection rule clears all levels through log 2
by N² replacements almost surely on each row. Thus the time condition
for the joint law is automatic throughout this interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} (M : Model d) {H : ℝ}

/-- The actual uncapped observations agree with the finite computation
through event N² simultaneously for every mark and all four kinds. -/
theorem mirrorUncappedStatistic_eq (hT : M.T = 1) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ (b : ℝ), b ≤ Real.log 2 →
    ∀ (f : Point d → ℝ) (i : Fin 4),
      firstStrictValue n b ((mirrorSchedule M).currentMass n ω)
        (fun j => (mirrorSchedule M).liveMean n ω j f) i =
        hitValue (mirrorSchedule M) (population n) b f i n ω := by
  filter_upwards [mirrorHit_strict M hT n] with ω hω
  intro b hb f i
  apply firstStrictValue_eq_hitValue
  rw [completed_population]
  exact ((mirrorSchedule M).antitone_currentMass n ω (mirrorHit_le M b n ω)).trans_lt
    (hω b hb).1

/-- No tail assumption beyond one mirror attempt and the stated levels.
Only time entries need the restriction to log 2. For bounded entries
beyond that range the non-hit convention remains in force. -/
theorem mirrorUncappedJointCLT (hT : M.T = 1) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (ht : ∀ i, (Q i).kind = .threshold 0 → ((Q i).time : ℝ) ≤ Real.log 2) :
    let S := mirrorSchedule M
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
  let S := mirrorSchedule M
  have hb (i) (hi : (Q i).kind = .threshold 0) (n) :
      ∀ᵐ ω ∂runLaw M.toSamplerData n, ∃ j ≤ (n+2)^2, S.currentMass n ω j < r (Q i).time := by
    filter_upwards [mirrorHit_strict M hT n] with ω hω
    exact ⟨_,mirrorHit_le M (Q i).time n ω,(hω _ (ht i hi)).1⟩
  exact uncappedTimeJointCLT S (mirrorSchedule_reversible M) hH Q
    (fun i hi n => (hb i hi n).mono fun _ ⟨j,_,hj⟩ => ⟨j,hj⟩)
    (fun i hi => uncappedTail_of_bound S (Q i) hi (hb i hi))

end ParticleReview
