module

public import ParticleBatchPolygon
public import ParticleBatchMoment
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Uniform moments for the two-death record polygon

The G3.42 bound applies to every deterministic bounded Borel mark. The
supremum is inside the row norm, including every fraction of the last cell. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch

theorem step_le_two (n : ℕ) : step n ≤ 2 := by
  apply (step_le n).trans
  rw [div_le_iff₀ (sub_pos.mpr (fraction_lt_one n))]
  have hb : fraction n ≤ 2 / 3 := by
    unfold fraction population
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem exists_unit_mark {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ g : Point d → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧ f = fun x => B * g x := by
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨fun x => f x / B, hf.div_const _, fun x => ?_, funext fun x => ?_⟩
  · rcases hB.eq_or_lt with rfl | h
    · simp
    · rw [abs_div, abs_of_pos h]
      exact (div_le_one h).mpr (hb x)
  · rcases hB.eq_or_lt with rfl | h
    · simpa using abs_nonpos_iff.mp (hb x)
    · exact (mul_div_cancel₀ _ h.ne').symm

theorem norm_fixedRecordPath_le (n : ℕ) (ω : Noise M n) (f : Point d → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ j, time n j ≤ H + step n →
      |centeredRecord S n ω j f| ≤ C) :
    ‖fixedRecordPath S n (H := H) f ω‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro t
  let j := completed n t
  have hj : time n j ≤ H := (time_completed_le n t.2.1).trans t.2.2
  have hl := hb j (hj.trans (le_add_of_nonneg_right (step_pos n).le))
  have hr := hb (j+1) (by rw [time_succ]; exact add_le_add_left hj _)
  let a := cellFraction n t
  have ha : 0 ≤ a := (cellFraction_mem n t.2.1).1
  have ha' : 0 ≤ 1-a := sub_nonneg.mpr (cellFraction_mem n t.2.1).2.le
  change |polygon S n ω t f| ≤ C
  rw [show polygon S n ω t f = (1-a)*centeredRecord S n ω j f +
      a*centeredRecord S n ω (j+1) f by unfold polygon a j; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg ha]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl ha') (mul_le_mul_of_nonneg_left hr ha)).trans_eq
    (by ring)

/-- One constant works for all rows and marks, with each mark fixed before
the row expectation. The norm on paths is the uniform norm on [0,H]. -/
theorem fixedRecordPath_moment (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → ∀ {B : ℝ},
      (∀ x, |f x| ≤ B) → MemLp (fixedRecordPath S n (H := H) f) p (runLaw M n) ∧
        lpNorm (fixedRecordPath S n (H := H) f) p (runLaw M n) ≤ K * B := by
  obtain ⟨K,hK,h⟩ := fluctuations_bound S hrev p hp (show 0 ≤ H + 2 by positivity)
  refine ⟨K,hK,?_⟩
  intro n f hf B hb
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨g,hg,bg,he⟩ := exists_unit_mark hf hb
  obtain ⟨Z,hn,hm,hl,hz⟩ := h n hg bg
  have hbound (ω) : ‖fixedRecordPath S n (H := H) g ω‖ ≤ Z ω :=
    norm_fixedRecordPath_le S n ω g (hn ω) (fun j hj =>
      (hz ω j (hj.trans (add_le_add_right (step_le_two n) _))).1)
  rw [he, fixedRecordPath_const_mul]
  refine ⟨(hm.mono' (measurable_fixedRecordPath S n (H := H) hg).aestronglyMeasurable
    (ae_of_all _ hbound)).const_smul _, ?_⟩
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hB, mul_comm K]
  exact mul_le_mul_of_nonneg_left ((lpNorm_mono_real hm hbound).trans hl) hB

end ParticleReview.Batch
