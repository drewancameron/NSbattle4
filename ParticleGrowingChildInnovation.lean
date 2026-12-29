module

public import ParticleGrowingInnovation
public import Mathlib.Probability.Martingale.Basic

/-! # Martingale and bracket on the clock of individual births

G2T.19 with one tick per child. The test at a tick can depend
deterministically on the batch index. For each completed prefix the
bracket contains the one-child covariance once for each slot. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

theorem sum_childIndex {A : Type*} [AddCommMonoid A] (J : ℕ) (F : ℕ → A) :
    (∑ q ∈ Finset.range (J * width k), F q) =
      ∑ j ∈ Finset.range J, ∑ i : Slot k, F (childIndex k j i) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ _ J]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun l => F (J * width k + l)) (width k)).symm

def childInnovation (q : ℕ) (f : Point d → ℝ) :=
  innovation S k (batchIndex k q) (childSlot k q) f

theorem childInnovation_index (j : ℕ) (i : Slot k) (f : Point d → ℝ) :
    childInnovation S k (childIndex k j i) f = innovation S k j i f := by
  rw [childInnovation, batchIndex_childIndex, childSlot_childIndex]

theorem abs_childInnovation_le (q : ℕ) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (ω : Noise M k) : |childInnovation S k q f ω| ≤ 2 * B :=
  abs_innovation_le S k _ _ hb ω

theorem measurable_childInnovation_succ (q : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[childFiltration M k (q+1)] (childInnovation S k q f) := by
  have h := measurable_innovation_succ S k (batchIndex k q) (childSlot k q) hf
  rw [childIndex_decompose] at h
  exact h

theorem measurable_childInnovation (q : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (childInnovation S k q f) :=
  measurable_innovation S k _ _ hf

theorem measurable_childCov (q : ℕ) {f g : Point d → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    Measurable[childFiltration M k q] (birthPredictableCov S k (batchIndex k q) f g) :=
  (measurable_birthPredictableCov_history S k _ hf hg).mono
    (history_le_childSigma M k _ (childSlot k q)) le_rfl

theorem condExp_childInnovation (q : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (runLaw M k)[childInnovation S k q f | childFiltration M k q] =ᵐ[runLaw M k] 0 := by
  simpa only [childIndex_decompose, childInnovation] using
    condExp_innovation S k (batchIndex k q) (childSlot k q) hf

theorem condExp_childInnovation_cov (q : ℕ) {f g : Point d → ℝ} (hf : BB f) (hg : BB g) :
    (runLaw M k)[childInnovation S k q f * childInnovation S k q g | childFiltration M k q]
      =ᵐ[runLaw M k] birthPredictableCov S k (batchIndex k q) f g := by
  simpa only [childIndex_decompose, childInnovation] using
    condExp_innovation_cov S k (batchIndex k q) (childSlot k q) hf hg

theorem childInnovation_martingale {f : ℕ → Point d → ℝ} (hf : ∀ q, BB (f q)) :
    Martingale (fun t => ∑ q ∈ Finset.range t, childInnovation S k q (f q))
      (childFiltration M k) (runLaw M k) := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro t
    apply Measurable.stronglyMeasurable
    change Measurable[childFiltration M k t] (∑ q ∈ Finset.range t, childInnovation S k q (f q))
    rw [show (∑ q ∈ Finset.range t, childInnovation S k q (f q)) =
      (fun ω => ∑ q ∈ Finset.range t, childInnovation S k q (f q) ω) from funext fun ω => Finset.sum_apply ..]
    apply Finset.measurable_sum
    intro q hq
    exact ((measurable_childInnovation_succ S k q (hf q).meas).mono
      ((childFiltration M k).mono (Finset.mem_range.mp hq)) le_rfl)
  · exact fun t => integrable_finsetSum' _ fun q _ => integrable_innovation S k _ _ (hf q)
  · intro t
    rw [Finset.sum_range_succ, add_sub_cancel_left]
    exact condExp_childInnovation S k t (hf t)

theorem childBracket_sum {f g : ℕ → Point d → ℝ}
    (hf : ∀ j, BB (f j)) (hg : ∀ j, BB (g j)) :
    ∀ᵐ ω ∂runLaw M k, ∀ J : ℕ,
      (∑ q ∈ Finset.range (J * width k), (runLaw M k)[childInnovation S k q (f (batchIndex k q)) *
        childInnovation S k q (g (batchIndex k q)) | childFiltration M k q] ω) =
      ∑ j ∈ Finset.range J, (width k : ℝ) * birthPredictableCov S k j (f j) (g j) ω := by
  filter_upwards [ae_all_iff.mpr (fun q => condExp_childInnovation_cov S k q
    (hf (batchIndex k q)) (hg (batchIndex k q)))] with ω he
  intro J
  simp_rw [he]
  rw [sum_childIndex k]
  simp [batchIndex_childIndex, Slot, width, nsmul_eq_mul]

end ParticleReview.Growing
