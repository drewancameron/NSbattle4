module

public import RefreshBackward
public import ParticleGrowingRecords
public import ParticleGrowingMesh
public import ParticleGrowingInnovation

/-! # Initialization and completed innovations for arbitrary widths

In the finite projections of G2T.19–21 and G2T.37–39 the initial test
and the innovation curve are independent choices. Batch j+1 enters
only on completion, with all children tested at its right endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def batchInnovation (k : Width n) (j : ℕ) (f : Point d → ℝ) (ω : Noise M k) :=
  ∑ i, innovation S k j i f ω

theorem measurable_batchInnovation (k : Width n) (j : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) : Measurable (batchInnovation S k j f) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_innovation S k j i hf

theorem abs_batchInnovation_le (k : Width n) (j : ℕ) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (ω : Noise M k) :
    |batchInnovation S k j f ω| ≤ (width k : ℝ) * (2*B) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_innovation_le S k j i hb ω).trans_eq ?_
  simp [Slot, width]

def generalDrivingNoise (t : ℝ) (g : Point d → ℝ) (U : ℝ → Point d → ℝ)
    (k : Width n) (ω : Noise M k) : ℝ :=
  centeredRecord S k ω 0 g + (∑ j ∈ Finset.range (completed k t),
    batchInnovation S k j (U (time k (j+1))) ω) / Real.sqrt (population n)

theorem centeredRecord_zero (k : Width n) (ω : Noise M k) (g : Point d → ℝ) :
    centeredRecord S k ω 0 g = Real.sqrt (population n) *
      ((∑ i, g (ω.1 i)) / population n - ∫ x, g x ∂M.prior) := by
  simp [centeredRecord, recordMean, center]

theorem measurable_drivingSum (t : ClockInterval H) (U : ℝ → Point d → ℝ) (k : Width n)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s)) :
    Measurable (fun ω => (∑ j ∈ Finset.range (completed k t),
      batchInnovation S k j (U (time k (j+1))) ω) / Real.sqrt (population n)) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j hk
  have ht : time k (j+1) ∈ Icc 0 H :=
    ⟨time_nonneg k _, (time_succ_le_of_lt_completed k (Finset.mem_range.mp hk)).trans t.2.2⟩
  exact measurable_batchInnovation S k j (hm _ ht)

theorem measurable_generalDrivingNoise (t : ClockInterval H)
    (g : Point d → ℝ) (U : ℝ → Point d → ℝ) (k : Width n) (hg : Measurable g)
    (hm : ∀ s ∈ Icc 0 H, Measurable (U s)) :
    Measurable (generalDrivingNoise S t g U k) :=
  (measurable_const.mul ((measurable_recordMean S k 0 hg).sub measurable_const)).add
    (measurable_drivingSum S t U k hm)

def backwardNoise (t : ℝ) (f : Point d → ℝ) :=
  generalDrivingNoise (n := n) S t (refreshBackward M S.moves 0 t f)
    (fun s => refreshBackward M S.moves s t f)

end ParticleReview.Growing
