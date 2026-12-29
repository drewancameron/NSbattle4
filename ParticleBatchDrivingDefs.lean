module

public import ParticleBatchRecords
public import ParticleBatchMesh
public import ParticleBatchBernstein

/-! # Initialization and completed innovations for two simultaneous deaths

In the finite projections of G2T.19–21 and G2T.37–39 the initial test
and the innovation curve are independent choices. Batch k+1 enters
only on completion, with both children tested at its right endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def generalDrivingNoise (t : ℝ) (g : Point d → ℝ) (U : ℝ → Point d → ℝ)
    (n : ℕ) (ω : Noise M n) : ℝ :=
  centeredRecord S n ω 0 g + (∑ k ∈ Finset.range (completed n t),
    innovation S n k (U (time n (k+1))) ω) / Real.sqrt (population (n+1))

theorem centeredRecord_zero (n : ℕ) (ω : Noise M n) (g : Point d → ℝ) :
    centeredRecord S n ω 0 g = Real.sqrt (population (n+1)) *
      ((∑ i, g (ω.1 i)) / population (n+1) - ∫ x, g x ∂M.prior) := by
  simp [centeredRecord, recordMean, center]

theorem measurable_drivingSum (t : ClockInterval H) (U : ℝ → Point d → ℝ) (n : ℕ)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s)) :
    Measurable (fun ω => (∑ k ∈ Finset.range (completed n t),
      innovation S n k (U (time n (k+1))) ω) / Real.sqrt (population (n+1))) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k hk
  have ht : time n (k+1) ∈ Icc 0 H :=
    ⟨time_nonneg n _, (time_succ_le_of_lt_completed n (Finset.mem_range.mp hk)).trans t.2.2⟩
  exact (measurable_innovation_succ S n k (hm _ ht)).mono ((historyFiltration M n).le _) le_rfl

theorem measurable_generalDrivingNoise (t : ClockInterval H)
    (g : Point d → ℝ) (U : ℝ → Point d → ℝ) (n : ℕ) (hg : Measurable g)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s)) :
    Measurable (generalDrivingNoise S t g U n) :=
  (measurable_const.mul ((measurable_recordMean S n 0 hg).sub measurable_const)).add
    (measurable_drivingSum S t U n hm)

end ParticleReview.Batch
