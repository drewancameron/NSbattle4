module

public import ParticleGrowingBalance
public import ParticleGrowingFluid

/-! # Historical records on the arbitrary-width row

Each birth in batch i+1 enters the record with weight 1/N. The identity
with the live and deleted labels holds for all noise streams and counts
every occurrence separately, including copies at the boundary. This is
the accounting step for the rank trim in ParticleGrowingTrim (G2T.6).
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n) (ω : Noise M k)

def recordMean (j : ℕ) (f : Point d → ℝ) : ℝ :=
  ((∑ i, f (ω.1 i)) + ∑ l ∈ Finset.range j,
    (∑ a, f (birth S k ω (l+1) a))) / population n

theorem recordMean_succ (j : ℕ) (f : Point d → ℝ) :
    recordMean S k ω (j+1) f = recordMean S k ω j f +
      (∑ a, f (birth S k ω (j+1) a)) / population n := by
  rw [recordMean, Finset.sum_range_succ, ← add_assoc, add_div, recordMean]

theorem measurable_recordMean (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ξ => recordMean S k ξ j f) := by
  unfold recordMean
  exact ((Finset.measurable_fun_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp
    measurable_fst)).add (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun a _ =>
        hf.comp ((measurable_pi_apply a).comp (measurable_birth S k (i+1))))).div_const _

theorem recordMean_one (j : ℕ) :
    recordMean S k ω j (fun _ => 1) = 1 + j * fraction k := by
  induction j with
  | zero =>
    simp [recordMean, Label, population]
    positivity
  | succ j ih =>
    simp only [recordMean_succ, ih, Nat.cast_succ, fraction,Finset.sum_const,
      Finset.card_univ, Slot, width, Fintype.card_fin, nsmul_eq_mul]
    ring

def centeredRecord (j : ℕ) (f : Point d → ℝ) : ℝ :=
  Real.sqrt (population n) * (recordMean S k ω j f - center M k j f)

theorem centeredRecord_one (j : ℕ) : centeredRecord S k ω j (fun _ => 1) = 0 := by
  rw [centeredRecord, recordMean_one, center_one, sub_self, mul_zero]

theorem recordMean_nonneg (j : ℕ) {f : Point d → ℝ} (hf : 0 ≤ f) :
    0 ≤ recordMean S k ω j f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hf _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _)) (by unfold population; positivity)

theorem recordMean_mono (j : ℕ) {f g : Point d → ℝ} (hfg : f ≤ g) :
    recordMean S k ω j f ≤ recordMean S k ω j g :=
  div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum fun _ _ => hfg _)
    (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hfg _)) (by unfold population; positivity)

theorem abs_recordMean_le (j : ℕ) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |recordMean S k ω j f| ≤ (1+j*fraction k)*C := by
  have hN : 0 < population n := by unfold population; positivity
  rw [← recordMean_one S k ω j, recordMean, recordMean, abs_div, abs_of_pos hN,
    div_mul_eq_mul_div, add_mul, Finset.sum_mul, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => by simpa using hb (ω.1 i))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by simpa using hb _)

theorem recordMean_eq_live_add_deleted (j : ℕ) (f : Point d → ℝ) :
    population n * recordMean S k ω j f =
      (∑ i, f (live S k ω j i)) + ∑ l ∈ Finset.range j,
        (∑ a, f (deleted S k ω (l+1) a)) := by
  have hN : population n ≠ 0 := by unfold population; positivity
  induction j with
  | zero => simp [recordMean, live, mul_div_cancel₀ _ hN]
  | succ j ih =>
    rw [recordMean_succ, mul_add, mul_div_cancel₀ _ hN, ih, Finset.sum_range_succ]
    linarith only [liveSum_succ_sub S k ω j f]

/-- The K victims of the next batch and all earlier deletions appear
outside the frozen pool. -/
theorem record_partition (j : ℕ) (f : Point d → ℝ) :
    let X := live S k ω j
    let o := (ω.2 j).1
    population n * recordMean S k ω j f =
      (∑ i, f (X (survivor M k X o i))) + ∑ l ∈ Finset.range (j+1),
        (∑ a, f (deleted S k ω (l+1) a)) := by
  intro X o
  rw [recordMean_eq_live_add_deleted, ← partition_sum M k X o (fun i => f (live S k ω j i)),
    Finset.sum_range_succ]
  have h : deleted S k ω (j+1) = (fun a => X (victims M k X o a)) := rfl
  rw [h]
  dsimp only [X]
  ring

theorem survivorSum_le_record (j : ℕ) {f : Point d → ℝ} (hf : 0 ≤ f) :
    (∑ i, f (live S k ω j (survivor M k (live S k ω j) (ω.2 j).1 i))) ≤
      population n * recordMean S k ω j f := by
  rw [record_partition]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _)

end ParticleReview.Growing
