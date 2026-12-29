module

public import ParticleBatchRecords
public import ParticleBatchMesh
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import all CenteredClassDrift

/-! # Interpolating a two-death record on the logarithmic mesh

G3.47–48 with the completed pair as one increment. The two endpoints use
their own discrete centers. A partial cell uses the next pair even at the
right boundary of the time interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch

def cellFraction (n : ℕ) (t : ℝ) : ℝ := t / step n - completed n t

theorem cellFraction_mem (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cellFraction n t ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (div_nonneg ht (step_pos n).le)),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

/-- Fraction of the j+1 cell traversed by t, clamped to [0,1]. -/
def cellWeight (n : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  min 1 (max 0 (t / step n - j))

theorem sum_cellWeight (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : completed n t < k)
    (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range k, cellWeight n t j * g j) =
    (∑ j ∈ Finset.range (completed n t), g j) + cellFraction n t * g (completed n t) := by
  have hl : (completed n t : ℝ) ≤ t / step n := Nat.floor_le (div_nonneg ht (step_pos n).le)
  have hu : t / step n < (completed n t : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← Finset.sum_subset (Finset.range_mono hk : Finset.range (completed n t + 1) ⊆ Finset.range k)
    (fun j _ hj => by
      have h : (completed n t : ℝ) + 1 ≤ j := by
        exact_mod_cast Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)
      simp [cellWeight,max_eq_left (show t / step n - j ≤ 0 by linarith)]),
    Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have h : (j : ℝ) + 1 ≤ completed n t := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    simp [cellWeight, min_eq_left (show 1 ≤ max 0 (t / step n - j) from
      le_max_of_le_right (by linarith))]
  · rw [cellWeight,max_eq_right (by linarith),min_eq_right (by linarith)]
    rfl

theorem cellWeight_sub_mem (n j : ℕ) {s t : ℝ} (hst : s ≤ t) :
    cellWeight n t j - cellWeight n s j ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_right (div_le_div_of_nonneg_right hst (step_pos n).le) _))),
    (sub_le_self _ (le_min zero_le_one (le_max_left _ _))).trans (min_le_left _ _)⟩

theorem sum_cellWeight_sub (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {k : ℕ} (hs' : completed n s < k) (ht' : completed n t < k) :
    (∑ j ∈ Finset.range k, (cellWeight n t j - cellWeight n s j)) = (t - s) / step n := by
  have h u (hu : 0 ≤ u) (hk : completed n u < k) :
      (∑ j ∈ Finset.range k, cellWeight n u j) = u / step n := by
    simpa [cellFraction] using sum_cellWeight n hu hk (fun _ => 1)
  rw [Finset.sum_sub_distrib, h t ht ht', h s hs hs', sub_div]

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (n : ℕ) (ω : Noise M n)

theorem centeredRecord_const_mul (j : ℕ) (c : ℝ) (f : Point d → ℝ) :
    centeredRecord S n ω j (fun x => c * f x) = c * centeredRecord S n ω j f := by
  have he t : fluidLiveMean M t (fun x => c * f x) = c * fluidLiveMean M t f := by
    rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral, integral_const_mul, mul_div_assoc]
  simp only [centeredRecord, recordMean, center, he, integral_const_mul,
    ← mul_add, ← Finset.mul_sum]
  ring

def polygon (t : ℝ) (f : Point d → ℝ) : ℝ :=
  centeredRecord S n ω (completed n t) f + cellFraction n t *
    (centeredRecord S n ω (completed n t + 1) f - centeredRecord S n ω (completed n t) f)

theorem polygon_time (j : ℕ) (f : Point d → ℝ) :
    polygon S n ω (time n j) f = centeredRecord S n ω j f := by
  rw [polygon,cellFraction,completed_time,time,mul_div_cancel_right₀ _ (step_pos n).ne']
  ring

theorem polygon_eq_sum {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : completed n t < k)
    (f : Point d → ℝ) :
    polygon S n ω t f = centeredRecord S n ω 0 f +
      ∑ j ∈ Finset.range k, cellWeight n t j *
        (centeredRecord S n ω (j+1) f - centeredRecord S n ω j f) := by
  rw [sum_cellWeight n ht hk, Finset.sum_range_sub (fun j => centeredRecord S n ω j f), polygon]
  ring

theorem continuous_polygon {H : ℝ} (f : Point d → ℝ) :
    Continuous (fun t : ClockInterval H => polygon S n ω t f) := by
  have he (t : ClockInterval H) := polygon_eq_sum S n ω t.2.1
    (Nat.lt_succ_of_le (completed_mono n t.2.2)) f
  simp_rw [he]
  unfold cellWeight
  fun_prop

def fixedRecordPath {H : ℝ} (f : Point d → ℝ) (ξ : Noise M n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => polygon S n ξ t f, continuous_polygon S n ξ f⟩

theorem measurable_polygon (t : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ξ => polygon S n ξ t f) := by
  have h j : Measurable (fun ξ => centeredRecord S n ξ j f) :=
    measurable_const.mul ((measurable_recordMean S n j hf).sub_const _)
  exact (h _).add (measurable_const.mul ((h _).sub (h _)))

theorem measurable_fixedRecordPath {H : ℝ} {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fixedRecordPath S n (H := H) f) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => measurable_polygon S n t hf

theorem fixedRecordPath_const_mul {H : ℝ} (c : ℝ) (f : Point d → ℝ) :
    fixedRecordPath S n (H := H) (fun x => c * f x) = c • fixedRecordPath S n (H := H) f := by
  ext ξ t
  change polygon S n ξ t _ = c * polygon S n ξ t _
  simp only [polygon, centeredRecord_const_mul]
  ring

theorem abs_polygon_sub_record_le {s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |polygon S n ω s f - centeredRecord S n ω (completed n s) f| ≤
      4 * B / Real.sqrt (population (n+1)) := by
  let j := completed n s
  let y := birth S n ω (j+1)
  have hN : 0 < population (n+1) := by unfold population; positivity
  have hsqrt := Real.sqrt_pos.mpr hN
  have he : centeredRecord S n ω (j+1) f - centeredRecord S n ω j f =
      (f y.1 + f y.2 - 2 * fluidLiveMean M (time n (j+1)) f) / Real.sqrt (population (n+1)) := by
    rw [centeredRecord,centeredRecord,recordMean_succ,center_succ,fraction]
    unfold y
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  rw [polygon, add_sub_cancel_left, abs_mul, abs_of_nonneg (cellFraction_mem n hs).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (cellFraction_mem n hs).2.le).trans ?_
  rw [he, abs_div, abs_of_pos hsqrt]
  apply div_le_div_of_nonneg_right _ hsqrt.le
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [(abs_add_le ..).trans (add_le_add (hb y.1) (hb y.2)),
    abs_fluidLiveMean_le_bound M (time_nonneg n (j+1)) hb]

end ParticleReview.Batch
