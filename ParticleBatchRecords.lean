module

public import ParticleBatchBalance
public import ParticleBatchFluid

/-! # Historical records on the two-death row

Both births in batch i+1 enter the record with weight 1/N. The identity
with the live and deleted labels holds for all noise streams and counts
every occurrence separately, including copies at the boundary. This is
the accounting step for the rank trim in ParticleBatchTrim (G2T.6).
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (n : ℕ) (ω : Noise M n)

def recordMean (k : ℕ) (f : Point d → ℝ) : ℝ :=
  ((∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k,
    (f (birth S n ω (j+1)).1 + f (birth S n ω (j+1)).2)) / population (n+1)

theorem recordMean_succ (k : ℕ) (f : Point d → ℝ) :
    recordMean S n ω (k+1) f = recordMean S n ω k f +
      (f (birth S n ω (k+1)).1 + f (birth S n ω (k+1)).2) / population (n+1) := by
  rw [recordMean, Finset.sum_range_succ, ← add_assoc, add_div, recordMean]

theorem measurable_recordMean (k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ξ => recordMean S n ξ k f) := by
  unfold recordMean
  exact ((Finset.measurable_fun_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp
    measurable_fst)).add (Finset.measurable_fun_sum _ fun i _ =>
      (hf.comp (measurable_birth S n (i+1)).fst).add
        (hf.comp (measurable_birth S n (i+1)).snd))).div_const _

theorem recordMean_one (k : ℕ) :
    recordMean S n ω k (fun _ => 1) = 1 + k * fraction n := by
  induction k with
  | zero =>
    simp [recordMean, Label, population]
    positivity
  | succ k ih =>
    rw [recordMean_succ, ih, Nat.cast_succ, fraction]
    ring

def centeredRecord (k : ℕ) (f : Point d → ℝ) : ℝ :=
  Real.sqrt (population (n+1)) * (recordMean S n ω k f - center M n k f)

theorem centeredRecord_one (k : ℕ) : centeredRecord S n ω k (fun _ => 1) = 0 := by
  rw [centeredRecord, recordMean_one, center_one, sub_self, mul_zero]

theorem recordMean_nonneg (k : ℕ) {f : Point d → ℝ} (hf : 0 ≤ f) :
    0 ≤ recordMean S n ω k f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hf _)
    (Finset.sum_nonneg fun _ _ => add_nonneg (hf _) (hf _))) (by unfold population; positivity)

theorem recordMean_mono (k : ℕ) {f g : Point d → ℝ} (hfg : f ≤ g) :
    recordMean S n ω k f ≤ recordMean S n ω k g :=
  div_le_div_of_nonneg_right (add_le_add (Finset.sum_le_sum fun _ _ => hfg _)
    (Finset.sum_le_sum fun _ _ => add_le_add (hfg _) (hfg _))) (by unfold population; positivity)

theorem abs_recordMean_le (k : ℕ) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |recordMean S n ω k f| ≤ (1+k*fraction n)*C := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  rw [← recordMean_one S n ω k, recordMean, recordMean, abs_div, abs_of_pos hN,
    div_mul_eq_mul_div, add_mul, Finset.sum_mul, Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hN.le
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => by simpa using hb (ω.1 i))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [add_mul, one_mul]
    exact (abs_add_le ..).trans (add_le_add (hb _) (hb _))

theorem recordMean_eq_live_add_deleted (k : ℕ) (f : Point d → ℝ) :
    population (n+1) * recordMean S n ω k f =
      (∑ i, f (live S n ω k i)) + ∑ j ∈ Finset.range k,
        (f (deleted S n ω (j+1)).1 + f (deleted S n ω (j+1)).2) := by
  have hN : population (n+1) ≠ 0 := by unfold population; positivity
  induction k with
  | zero => simp [recordMean, live, mul_div_cancel₀ _ hN]
  | succ k ih =>
    rw [recordMean_succ, mul_add, mul_div_cancel₀ _ hN, ih, Finset.sum_range_succ]
    linarith only [liveSum_succ_sub S n ω k f]

/-- The two victims of the next batch and all earlier deletions appear
outside the frozen pool. -/
theorem record_partition (k : ℕ) (f : Point d → ℝ) :
    let X := live S n ω k
    let o := (ω.2 k).1
    population (n+1) * recordMean S n ω k f =
      (∑ i, f (X (survivor M X o i))) + ∑ j ∈ Finset.range (k+1),
        (f (deleted S n ω (j+1)).1 + f (deleted S n ω (j+1)).2) := by
  intro X o
  rw [recordMean_eq_live_add_deleted, partition_sum M X o (fun i => f (live S n ω k i)),
    Finset.sum_range_succ]
  have h : deleted S n ω (k+1) = (X (first M X o), X (second M X o)) := rfl
  rw [h]
  dsimp only [X]
  ring

theorem survivorSum_le_record (k : ℕ) {f : Point d → ℝ} (hf : 0 ≤ f) :
    (∑ i, f (live S n ω k (survivor M (live S n ω k) (ω.2 k).1 i))) ≤
      population (n+1) * recordMean S n ω k f := by
  rw [record_partition]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => add_nonneg (hf _) (hf _))

end ParticleReview.Batch
