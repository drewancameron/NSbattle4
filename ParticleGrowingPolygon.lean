module

public import ParticleGrowingDrivingDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import all CenteredClassDrift

/-! # Interpolating records and innovations on the logarithmic mesh

G3.47–48 for widths varying with population. The record uses the
discrete center at each endpoint. A partial cell interpolates the whole
next batch, including every slot with the same weight. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {n : ℕ}

def cellFraction (k : Width n) (t : ℝ) : ℝ := t / step k - completed k t

theorem cellFraction_mem (k : Width n) {t : ℝ} (ht : 0 ≤ t) :
    cellFraction k t ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (div_nonneg ht (step_pos k).le)),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

/-- Fraction of the j+1 cell traversed by t, clamped to [0,1]. -/
def cellWeight (k : Width n) (t : ℝ) (j : ℕ) : ℝ :=
  min 1 (max 0 (t / step k - j))

theorem sum_cellWeight (k : Width n) {t : ℝ} (ht : 0 ≤ t) {l : ℕ} (hl : completed k t < l)
    (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range l, cellWeight k t j * g j) =
    (∑ j ∈ Finset.range (completed k t), g j) + cellFraction k t * g (completed k t) := by
  have hlow : (completed k t : ℝ) ≤ t / step k := Nat.floor_le (div_nonneg ht (step_pos k).le)
  have hu : t / step k < (completed k t : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← Finset.sum_subset (Finset.range_mono hl : Finset.range (completed k t + 1) ⊆ Finset.range l)
    (fun j _ hj => by
      have h : (completed k t : ℝ) + 1 ≤ j := by
        exact_mod_cast Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)
      simp [cellWeight,max_eq_left (show t / step k - j ≤ 0 by linarith)]),
    Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have h : (j : ℝ) + 1 ≤ completed k t := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    simp [cellWeight, min_eq_left (show 1 ≤ max 0 (t / step k - j) from
      le_max_of_le_right (by linarith))]
  · rw [cellWeight,max_eq_right (by linarith),min_eq_right (by linarith)]
    rfl

theorem cellWeight_sub_mem (k : Width n) (j : ℕ) {s t : ℝ} (hst : s ≤ t) :
    cellWeight k t j - cellWeight k s j ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
    (sub_le_sub_right (div_le_div_of_nonneg_right hst (step_pos k).le) _))),
    (sub_le_self _ (le_min zero_le_one (le_max_left _ _))).trans (min_le_left _ _)⟩

theorem sum_cellWeight_sub (k : Width n) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {l : ℕ} (hs' : completed k s < l) (ht' : completed k t < l) :
    (∑ j ∈ Finset.range l, (cellWeight k t j - cellWeight k s j)) = (t - s) / step k := by
  have h u (hu : 0 ≤ u) (hl : completed k u < l) :
      (∑ j ∈ Finset.range l, cellWeight k u j) = u / step k := by
    simpa [cellFraction] using sum_cellWeight k hu hl (fun _ => 1)
  rw [Finset.sum_sub_distrib, h t ht ht', h s hs hs', sub_div]

section Records
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) (ω : Noise M k)

theorem centeredRecord_const_mul (j : ℕ) (c : ℝ) (f : Point d → ℝ) :
    centeredRecord S k ω j (fun x => c * f x) = c * centeredRecord S k ω j f := by
  have he t : fluidLiveMean M t (fun x => c * f x) = c * fluidLiveMean M t f := by
    rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral, integral_const_mul, mul_div_assoc]
  simp only [centeredRecord, recordMean, center, he, integral_const_mul,
    ← mul_add, ← Finset.mul_sum]
  ring

def polygon (t : ℝ) (f : Point d → ℝ) : ℝ :=
  centeredRecord S k ω (completed k t) f + cellFraction k t *
    (centeredRecord S k ω (completed k t + 1) f - centeredRecord S k ω (completed k t) f)

theorem polygon_time (j : ℕ) (f : Point d → ℝ) :
    polygon S k ω (time k j) f = centeredRecord S k ω j f := by
  rw [polygon,cellFraction,completed_time,time,mul_div_cancel_right₀ _ (step_pos k).ne']
  ring

theorem polygon_eq_sum {t : ℝ} (ht : 0 ≤ t) {l : ℕ} (hl : completed k t < l)
    (f : Point d → ℝ) :
    polygon S k ω t f = centeredRecord S k ω 0 f +
      ∑ j ∈ Finset.range l, cellWeight k t j *
        (centeredRecord S k ω (j+1) f - centeredRecord S k ω j f) := by
  rw [sum_cellWeight k ht hl, Finset.sum_range_sub (fun j => centeredRecord S k ω j f), polygon]
  ring

theorem continuous_polygon {H : ℝ} (f : Point d → ℝ) :
    Continuous (fun t : ClockInterval H => polygon S k ω t f) := by
  have he (t : ClockInterval H) := polygon_eq_sum S k ω t.2.1
    (Nat.lt_succ_of_le (completed_mono k t.2.2)) f
  simp_rw [he]
  unfold cellWeight
  fun_prop

def fixedRecordPath {H : ℝ} (f : Point d → ℝ) (ξ : Noise M k) : C(ClockInterval H, ℝ) :=
  ⟨fun t => polygon S k ξ t f, continuous_polygon S k ξ f⟩

theorem measurable_polygon (t : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ξ => polygon S k ξ t f) := by
  have h j : Measurable (fun ξ => centeredRecord S k ξ j f) :=
    measurable_const.mul ((measurable_recordMean S k j hf).sub_const _)
  exact (h _).add (measurable_const.mul ((h _).sub (h _)))

theorem measurable_fixedRecordPath {H : ℝ} {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fixedRecordPath S k (H := H) f) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => measurable_polygon S k t hf

theorem fixedRecordPath_const_mul {H : ℝ} (c : ℝ) (f : Point d → ℝ) :
    fixedRecordPath S k (H := H) (fun x => c * f x) = c • fixedRecordPath S k (H := H) f := by
  ext ξ t
  change polygon S k ξ t _ = c * polygon S k ξ t _
  simp only [polygon, centeredRecord_const_mul]
  ring

theorem abs_polygon_sub_record_le {s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |polygon S k ω s f - centeredRecord S k ω (completed k s) f| ≤
      (width k : ℝ) / Real.sqrt (population n) * (2*B) := by
  let j := completed k s
  let y := birth S k ω (j+1)
  have hN : 0 < population n := by unfold population; positivity
  have hsqrt := Real.sqrt_pos.mpr hN
  have he : centeredRecord S k ω (j+1) f - centeredRecord S k ω j f =
      ((∑ i, f (y i)) - width k * fluidLiveMean M (time k (j+1)) f) / Real.sqrt (population n) := by
    rw [centeredRecord,centeredRecord,recordMean_succ,center_succ,fraction]
    unfold y
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  rw [polygon, add_sub_cancel_left, abs_mul, abs_of_nonneg (cellFraction_mem k hs).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (cellFraction_mem k hs).2.le).trans ?_
  rw [he, abs_div, abs_of_pos hsqrt, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hsqrt.le
  refine (abs_sub ..).trans ?_
  have hy : |∑ i, f (y i)| ≤ (width k : ℝ) * B := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hb (y i)).trans_eq ?_)
    simp [Slot,width]
  rw [abs_mul, Nat.abs_cast, two_mul, mul_add]
  exact add_le_add hy (mul_le_mul_of_nonneg_left
    (abs_fluidLiveMean_le_bound M (time_nonneg k (j+1)) hb) (Nat.cast_nonneg _))

end Records

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Interpolated innovation, excluding initialization. -/
def fixedInnovationPath (k : Width n) (f : Point d → ℝ) (ω : Noise M k) : C(ClockInterval H, ℝ) :=
  ⟨fun t => (∑ j ∈ Finset.range (completed k H + 1), cellWeight k t j *
      batchInnovation S k j f ω) / Real.sqrt (population n), by unfold cellWeight; fun_prop⟩

theorem measurable_fixedInnovationPath (k : Width n) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fixedInnovationPath S k (H := H) f) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
    (measurable_batchInnovation S k j hf)).div_const _

theorem fixedInnovationPath_zero (k : Width n) (f : Point d → ℝ) (ω : Noise M k) (hH : 0 ≤ H) :
    fixedInnovationPath S k f ω (⟨0,le_rfl,hH⟩ : ClockInterval H) = 0 := by
  simp [fixedInnovationPath,cellWeight]

end ParticleReview.Growing
