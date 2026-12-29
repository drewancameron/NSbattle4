module

public import ParticleGrowingDiagonal

/-! # Exact drift of the polygon on every cell

This analogue of G2T.60 uses the deterministic live mean at the right
endpoint. Each full cell contributes p times the predictive drift.
The final fractional innovation is separate from the completed sum
in the driving limit. The G2T.61 comparison is in the residual and
comparison modules. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {n : ℕ}

theorem integral_completed_step (k : Width n) (p : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => p (completed k s)) volume 0 t ∧
    (∫ s in (0:ℝ)..t, p (completed k s)) = step k *
      ((∑ j ∈ Finset.range (completed k t), p j) + cellFraction k t * p (completed k t)) := by
  let a := time k
  let F (s : ℝ) := p (completed k s)
  have hcell (j : ℕ) {b : ℝ} (hl : a j ≤ b) (hr : b ≤ a (j+1)) :
      IntervalIntegrable F volume (a j) b ∧
      (∫ s in a j..b, F s) = (b-a j)*p j := by
    have he : (Ioo (a j) b).EqOn F (fun _ => p j) := by
      intro s hs
      apply congrArg p
      have h₁ := (le_div_iff₀ (step_pos k)).mpr hs.1.le
      have h₂ := (div_lt_iff₀ (step_pos k)).mpr (hs.2.trans_le hr)
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h₁)).mpr ⟨h₁, by simpa using h₂⟩
    constructor
    · exact intervalIntegrable_const.congr_uIoo (uIoo_of_le hl ▸ he.symm)
    · rw [intervalIntegral.integral_congr_Ioo_of_le hl he, intervalIntegral.integral_const,
        smul_eq_mul]
  let l := completed k t
  have hl : a l ≤ t := time_completed_le k ht
  have hr : t ≤ a (l+1) := (lt_time_completed_succ k t).le
  have hfull (j : ℕ) := hcell j (b := a (j+1)) (time_mono k j.le_succ) le_rfl
  have hi := IntervalIntegrable.trans_iterate (n := l) (fun j _ => (hfull j).1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := l) (fun j _ => (hfull j).1)
  have hz : a 0 = 0 := by simp [a,time]
  rw [hz] at hi hsum
  refine ⟨hi.trans (hcell l hl hr).1, ?_⟩
  change (∫ s in 0..t, F s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (hcell l hl hr).1,
    ← hsum, (hcell l hl hr).2]
  have hw (j : ℕ) : a (j+1)-a j = step k := by simp [a,time_succ]
  simp_rw [(hfull _).2, hw, ← Finset.mul_sum]
  simp only [cellFraction, a, time, l]
  field_simp [(step_pos k).ne']

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def cellDrift (k : Width n) (f : Point d → ℝ) (s : ℝ) (ω : Noise M k) : ℝ :=
  fraction k / step k * predictiveDrift S k ω (completed k s) f

theorem polygon_equation (k : Width n) (ω : Noise M k) {t : ℝ} (ht : 0 ≤ t) (f : Point d → ℝ) :
    IntervalIntegrable (fun s => cellDrift S k f s ω) volume 0 t ∧
    polygon S k ω t f = centeredRecord S k ω 0 f +
      (∑ j ∈ Finset.range (completed k t), batchInnovation S k j f ω) / Real.sqrt (population n) +
      cellFraction k t * batchInnovation S k (completed k t) f ω / Real.sqrt (population n) +
      ∫ s in 0..t, cellDrift S k f s ω := by
  let D j := predictiveDrift S k ω j f
  obtain ⟨hi,he⟩ := integral_completed_step k D ht
  refine ⟨hi.const_mul _, ?_⟩
  rw [polygon, show (∫ s in 0..t, cellDrift S k f s ω) = _ from
    intervalIntegral.integral_const_mul _ (fun s => D (completed k s)), he,
    ← mul_assoc, div_mul_cancel₀ _ (step_pos k).ne']
  simp only [centeredRecord_eq_source_add_drift, sourceNumerator, Finset.range_zero,
    Finset.sum_empty, Finset.sum_range_succ, batchInnovation, D]
  ring

end ParticleReview.Growing
