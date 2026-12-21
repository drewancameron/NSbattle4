module

public import ParticleG3Product

/-! # Predictable weights in the two-slot recursion -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {t : ℝ}
    {U : ℝ → Point d → ℝ} {D X : G3Array M}

theorem G3Slot.path_meas (h : G3Slot S t U D X) (n k : ℕ) (hk : k ≤ completed n t)
    (a : Label n) : Measurable[completedFiltration M.toSamplerData n k] (g3Path S U D n k a) := by
  have hh : Measurable[completedFiltration M.toSamplerData n k]
      (completedHistory M.toSamplerData n k) := comap_measurable _
  have hr := h.regular.g3Centered_on M le_rfl
  refine ((hr.1 0 ⟨le_rfl,h.time⟩).comp ((measurable_pi_apply a).comp hh.fst)).add
    (Finset.measurable_fun_sum _ fun j hj => ?_)
  have hj' := (Finset.mem_range.mp hj).trans_le hk
  have hb := (hr.1 _ (familyGrid_mem h.time hj')).comp (familyBirth_measurable S n j)
  exact (((measurable_familyIncrement S n j a).mul hb).sub ((h.measurable n j hj' a).mono
    (deletionSigma_le_completed_succ M.toSamplerData n j) le_rfl)).mono
      ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj)) le_rfl

theorem G3Slot.path_bound (h : G3Slot S t U D X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n k, k ≤ completed n t → ∀ a ω,
      |g3Path S U D n k a ω| ≤ B * familyRecordCount S n k a ω := by
  obtain ⟨A,ha⟩ := (h.regular.g3Centered_on M le_rfl).2.1
  obtain ⟨C,hC,hc⟩ := h.bound
  have ht := h.time
  have hA := (abs_nonneg _).trans (ha 0 ⟨le_rfl,ht⟩ 0)
  refine ⟨A + t*C,by positivity,fun n k hk a ω => ?_⟩
  let R := familyRecordCount S n k a ω
  have hR : 0 ≤ R := zero_le_one.trans (familyRecordCount_bounds ..).1
  have hn : 0 < population n := by unfold population; positivity
  have hb (j) (hj : j ∈ Finset.range k) :
      |familyIncrement S n j a ω * g3Birth S U n j ω - D n j a ω| ≤
        A * familyIncrement S n j a ω + C / population n * R := by
    have hj' := (Finset.mem_range.mp hj).trans_le hk
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (familyIncrement_bounds ..).1,mul_comm A]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha _ (familyGrid_mem ht hj') _)
      (familyIncrement_bounds ..).1) ((hc _ _ hj' a ω).trans (mul_le_mul_of_nonneg_left
        (familyRecordCount_mono S n a ω (Finset.mem_range.mp hj).le) (by positivity)))
  rw [g3Path]
  apply (abs_add_le ..).trans
  apply (add_le_add (ha 0 ⟨le_rfl,ht⟩ _) ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum hb))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hk' : (k:ℝ) ≤ population n * t := (Nat.cast_le.mpr hk).trans
    (Nat.floor_le (mul_nonneg hn.le ht))
  apply (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk'
    (show 0 ≤ C / population n * R by positivity)))).trans_eq
  unfold R familyRecordCount
  field_simp
  ring

/-- Move the other path past its predictable decrement, leaving the birth out.
When that path has stopped it stays fixed, including its family labels. -/
def g3Before (S : RefreshSchedule M) (t : ℝ) (U : ℝ → Point d → ℝ) (D : G3Array M)
    (n j : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :=
  g3Path S U D n (min j (completed n t)) a ω - if j < completed n t then D n j a ω else 0

theorem G3Slot.before_meas (h : G3Slot S t U D X) (n j : ℕ) (a : Label n) :
    Measurable[deletionSigma M.toSamplerData n j] (g3Before S t U D n j a) := by
  refine ((h.path_meas n _ (min_le_right j _) a).mono
    (((completedFiltration M.toSamplerData n).mono (min_le_left ..)).trans
      (completed_le_deletionSigma M.toSamplerData n j)) le_rfl).sub ?_
  by_cases hj : j < completed n t
  · simpa only [ite_eq_left hj] using (show Measurable[deletionSigma M.toSamplerData n j]
      (fun ω => D n j a ω) from h.measurable n j hj a)
  · simp only [ite_eq_right hj]
    exact measurable_const

theorem G3Slot.before_bound (h : G3Slot S t U D X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j a ω,
      |g3Before S t U D n j a ω| ≤ B * familyRecordCount S n j a ω := by
  obtain ⟨A,hA,ha⟩ := h.path_bound
  obtain ⟨C,hC,hc⟩ := h.bound
  refine ⟨A+C,by positivity,fun n j a ω => ?_⟩
  have hd := zero_le_one.trans (familyRecordCount_bounds S n j a ω).1
  rw [g3Before,add_mul]
  refine (abs_sub ..).trans (add_le_add ((ha n _ (min_le_right j _) a ω).trans
    (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω (min_le_left ..)) hA)) ?_)
  split
  · exact (hc _ _ ‹_› a ω).trans (mul_le_mul_of_nonneg_right
      (div_le_self hC (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])) hd)
  · rw [abs_zero]; positivity

end ParticleReview
