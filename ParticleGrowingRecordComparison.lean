module

public import ParticleGrowingSingle
public import ParticleGrowingRecords
public import ParticleGrowingShift

/-! # Two checks on the physical historical record

At width one the scheduled and batch records agree exactly at matched
event counts. At growing widths a continuous centre can already fail
on the constant test, independently of the transition kernel. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem recordMean_single (n : ℕ) (ω : Noise M (0 : Width n)) (j : ℕ) (f : Point d → ℝ) :
    recordMean S (0 : Width n) ω j f = S.recordMean n (singleNoise M n ω) j f := by
  rw [recordMean, add_div, RefreshSchedule.recordMean, RefreshSchedule.liveMean]
  congr 1
  apply congrArg (fun x : ℝ => x / population n)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (0 : Slot (0 : Width n)), birth_single]
  · intro i _ hi
    exact (hi (Fin.eq_zero (i : Fin 1))).elim
  · simp

theorem recordLaw_single (n j : ℕ) (f : Point d → ℝ) (hf : Measurable f) :
    (runLaw M (0 : Width n)).map (fun ω => recordMean S (0 : Width n) ω j f) =
      (NestedSampling.runLaw M.toSamplerData n).map (fun ω => S.recordMean n ω j f) := by
  have h := singleNoise_preserving M n
  simp_rw [recordMean_single]
  rw [← h.map_eq, Measure.map_map _ h.measurable]
  · rfl
  unfold RefreshSchedule.recordMean RefreshSchedule.liveMean
  exact ((Finset.measurable_fun_sum _ fun i _ =>
    hf.comp ((measurable_pi_apply i).comp (S.measurable_live n 0))).div_const _).add
      ((Finset.measurable_fun_sum _ fun i _ => hf.comp (S.measurable_birth n (i+1))).div_const _)

theorem unit_record_shift (K : ∀ n, Width n) (ω : ∀ n, Noise M (K n)) {c t : ℝ}
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c))
    (J : ℕ → ℕ) (hJ : Tendsto (fun n => J n * fraction (K n)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.sqrt (population n) *
      (recordMean S (K n) (ω n) (J n) (fun _ => 1) -
        fluidRecordMean M (time (K n) (J n)) (fun _ => 1))) atTop (𝓝 (-(t*c/2))) := by
  simp_rw [recordMean_one, ← center_one M]
  exact scaled_unit_center_shift K M hw J hJ

end ParticleReview.Growing
