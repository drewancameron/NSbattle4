module

public import ParticleBatchDiagonal

/-! # Exact drift of the polygon on every cell

G2T.60–61 for two simultaneous deaths. Each complete cell contributes
p times the predictive drift. The final fractional innovation is separate
from the completed sum used in the Gaussian driving limit. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch

theorem integral_completed_step (n : ℕ) (p : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => p (completed n s)) volume 0 t ∧
    (∫ s in (0:ℝ)..t, p (completed n s)) = step n *
      ((∑ j ∈ Finset.range (completed n t), p j) + cellFraction n t * p (completed n t)) := by
  let a := time n
  let F (s : ℝ) := p (completed n s)
  have hcell (j : ℕ) {b : ℝ} (hl : a j ≤ b) (hr : b ≤ a (j+1)) :
      IntervalIntegrable F volume (a j) b ∧
      (∫ s in a j..b, F s) = (b-a j)*p j := by
    have he : (Ioo (a j) b).EqOn F (fun _ => p j) := by
      intro s hs
      apply congrArg p
      have h₁ := (le_div_iff₀ (step_pos n)).mpr hs.1.le
      have h₂ := (div_lt_iff₀ (step_pos n)).mpr (hs.2.trans_le hr)
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁)).mpr ⟨h₁, by simpa using h₂⟩
    constructor
    · exact intervalIntegrable_const.congr_uIoo (uIoo_of_le hl ▸ he.symm)
    · rw [intervalIntegral.integral_congr_Ioo_of_le hl he, intervalIntegral.integral_const,
        smul_eq_mul]
  let k := completed n t
  have hl : a k ≤ t := time_completed_le n ht
  have hr : t ≤ a (k+1) := (lt_time_completed_succ n t).le
  have hfull (j : ℕ) := hcell j (b := a (j+1)) (time_mono n j.le_succ) le_rfl
  have hi := IntervalIntegrable.trans_iterate (n := k) (fun j _ => (hfull j).1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := k) (fun j _ => (hfull j).1)
  have hz : a 0 = 0 := by simp [a,time]
  rw [hz] at hi hsum
  refine ⟨hi.trans (hcell k hl hr).1, ?_⟩
  change (∫ s in 0..t, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (hcell k hl hr).1,
    ← hsum, (hcell k hl hr).2]
  have hw (j : ℕ) : a (j+1)-a j = step n := by simp [a,time_succ]
  simp_rw [(hfull _).2, hw, ← Finset.mul_sum]
  simp only [cellFraction, a, time, k]
  field_simp [(step_pos n).ne']

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def cellDrift (n : ℕ) (f : Point d → ℝ) (s : ℝ) (ω : Noise M n) : ℝ :=
  fraction n / step n * predictiveDrift S n ω (completed n s) f

theorem polygon_equation (n : ℕ) (ω : Noise M n) {t : ℝ} (ht : 0 ≤ t) (f : Point d → ℝ) :
    IntervalIntegrable (fun s => cellDrift S n f s ω) volume 0 t ∧
    polygon S n ω t f = centeredRecord S n ω 0 f +
      (∑ j ∈ Finset.range (completed n t), innovation S n j f ω) / Real.sqrt (population (n+1)) +
      cellFraction n t * innovation S n (completed n t) f ω / Real.sqrt (population (n+1)) +
      ∫ s in 0..t, cellDrift S n f s ω := by
  let D j := predictiveDrift S n ω j f
  obtain ⟨hi,he⟩ := integral_completed_step n D ht
  refine ⟨hi.const_mul _, ?_⟩
  rw [polygon, show (∫ s in 0..t, cellDrift S n f s ω) = _ from
    intervalIntegral.integral_const_mul _ (fun s => D (completed n s)), he,
    ← mul_assoc, div_mul_cancel₀ _ (step_pos n).ne']
  simp only [centeredRecord_eq_source_add_drift, sourceNumerator, Finset.range_zero,
    Finset.sum_empty, Finset.sum_range_succ, D]
  ring

end ParticleReview.Batch
