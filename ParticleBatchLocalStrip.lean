module

public import ParticleBatchError
public import ParticleBatchMesh
import CutoffTimeStrip

/-! # Swept prior strips for two-death batches (G4.26–27)

Use the entire cell for each completed batch. Throughout the cell the
reference cut at its right endpoint differs from the time cut by at
most p. The time integral is taken before varying the test.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem cell_cut_gap (n i : ℕ) {s : ℝ} (hs : s ∈ Icc (time n i) (time n (i+1))) :
    |r (time n (i+1)) - r s| ≤ fraction n := by
  have h₁ : r (time n (i+1)) ≤ r s := exp_le_exp.mpr (neg_le_neg hs.2)
  have h₂ : r s ≤ r (time n i) := exp_le_exp.mpr (neg_le_neg hs.1)
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub,r_time_succ]
  linarith only [h₂,mul_le_of_le_one_left (fraction_pos n).le (r_time_mem n i).2]

/-- The same threshold bound Q is used at every cell. No selection
of the mark depending on time is allowed in the sum. -/
theorem priorShift_sum_le (n : ℕ) (ω : Noise M n) {j : ℕ} {H Q : ℝ}
    (hj : time n j ≤ H) (hQ : 0 ≤ Q)
    (hq : ∀ i, time n i ≤ H →
      sqrt (population (n+1)) * |threshold S n ω i - r (time n (i+1))| ≤ Q)
    (hp : sqrt (population (n+1)) * fraction n ≤ 1)
    {g : Point d → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    fraction n * (∑ i ∈ Finset.range j, sqrt (population (n+1)) *
      |priorShift M n i (threshold S n ω i) g|) ≤
      2 * exp (2*H) * (Q+1) * ∫ x, |g x| ∂M.prior := by
  let u := sqrt (population (n+1))
  let η := (Q+1)/u
  let F (s : ℝ) (x : Point d) := if |r s - M.mass x| ≤ η then |g x| else 0
  let G (s : ℝ) := ∫ x, F s x ∂M.prior
  let W (i : ℕ) := |priorShift M n i (threshold S n ω i) g|
  have hu : 0 < u := by unfold u population; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  obtain ⟨hi,hle⟩ := integrated_prior_timeStrip_le M (time n j) hη hg hb
  have hs (i : ℕ) : time n i ≤ time n (i+1) := time_mono n (Nat.le_succ i)
  have hint (i : ℕ) (hij : i < j) :
      IntervalIntegrable G volume (time n i) (time n (i+1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs i)).mpr
      (hi.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (time_nonneg n i) (time_mono n hij))))
  have hcell (i : ℕ) (hij : i < j) : fraction n * W i ≤
      exp H * (∫ s in time n i..time n (i+1), G s) := by
    have ht := (time_mono n hij.le).trans hj
    let q := threshold S n ω i
    let b := r (time n (i+1))
    let A := M.mass ⁻¹' Ico (min q b) (max q b)
    have hA : MeasurableSet A := M.measurable_mass measurableSet_Ico
    refine (mul_le_mul_of_nonneg_right (fraction_le_step n) (abs_nonneg _)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    have he : step n * W i = ∫ _s in time n i..time n (i+1), W i := by
      rw [intervalIntegral.integral_const,smul_eq_mul,time_succ,add_sub_cancel_left]
    rw [he]
    refine intervalIntegral.integral_mono_on (hs i) intervalIntegrable_const
      ((hint i hij).const_mul _) ?_
    intro s hsi
    have hi' : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)
    have hm : MeasurableSet {x | |r s - M.mass x| ≤ η} := by
      have := M.measurable_mass
      exact measurableSet_le (by fun_prop) measurable_const
    have hF : Integrable (F s) M.prior := hi'.abs.indicator hm
    unfold W; rw [priorShift, abs_mul, r, exp_neg, inv_inv, abs_of_pos (exp_pos _)]
    refine mul_le_mul (exp_le_exp.mpr ht)
      ((abs_prior_cutTest_sub_le_strip M q b hg hb).trans ?_) (abs_nonneg _) (exp_pos _).le
    rw [← integral_indicator hA]
    apply integral_mono (hi'.abs.indicator hA) hF
    intro x
    by_cases hx : x ∈ A
    · have hbx : |b-M.mass x| ≤ |q-b| := by
        rcases le_total q b with h|h
        · have h' : M.mass x ∈ Ico q b := by
            simpa only [A,mem_preimage,min_eq_left h,max_eq_right h] using hx
          rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,abs_of_nonneg (sub_nonneg.mpr h'.2.le)]
          exact sub_le_sub_left h'.1 _
        · have h' : M.mass x ∈ Ico b q := by
            simpa only [A,mem_preimage,min_eq_right h,max_eq_left h] using hx
          rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h'.1),neg_sub]
          exact sub_le_sub_right h'.2.le _
      have he : |r s - M.mass x| ≤ η := by
        refine (abs_sub_le _ b _).trans ((add_le_add (show |r s - b| ≤ fraction n from ?_) hbx).trans ?_)
        · rw [abs_sub_comm]
          exact cell_cut_gap n i hsi
        · apply (le_div_iff₀' hu).mpr
          rw [mul_add, add_comm]
          exact add_le_add (hq i ht) hp
      unfold F; rw [indicator_of_mem hx, ite_eq_left he]
    · rw [indicator_of_notMem hx]
      unfold F
      split <;> positivity
  have hsum := Finset.sum_le_sum (s := Finset.range j)
    (fun i h => hcell i (Finset.mem_range.mp h))
  rw [← Finset.mul_sum, ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals hint,
    show time n 0 = 0 by simp [time], intervalIntegral.integral_of_le (time_nonneg n _),
    setIntegral_congr_set Ioc_ae_eq_Icc] at hsum
  rw [← Finset.mul_sum, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_left hle (exp_pos H).le)) hu.le).trans ?_
  have hπ : 0 ≤ ∫ x, |g x| ∂M.prior := integral_nonneg fun _ => abs_nonneg _
  calc
    _ ≤ u * (exp H * (2 * exp H * η * ∫ x, |g x| ∂M.prior)) := by gcongr
    _ = _ := by
      rw [two_mul H, exp_add]
      unfold η
      field_simp

end ParticleReview.Batch
