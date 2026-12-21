module

public import ParticleG3Seed
public import ParticleG3Slot
public import ParticleFamilyIncidence

/-! # G3. Observed cut score and its variation

The live mean multiplies the whole accumulated control, after the last
replacement. The same mean is used for every family, including extinct ones.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H C : ℝ} {f : Point d → ℝ}

def cutScore (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) : ℝ :=
  familyLive S n k a ω f - S.liveMean n ω k f * seedControl S n k a ω

theorem cutScore_zero (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    cutScore S n 0 a ω f = f (ω.1 a) - S.liveMean n ω 0 f := by
  rw [cutScore,familyLive_zero,seedControl_zero,mul_one]

theorem cutScore_one (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    cutScore S n k a ω (fun _ => 1) = familyLiveCount S n k a ω - seedControl S n k a ω := by
  have h1 : S.liveMean n ω k (fun _ => 1) = 1 := by
    simp [RefreshSchedule.liveMean,Label]
    positivity
  rw [cutScore,familyLive_one,h1,one_mul]

theorem sum_cutScore (n k : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    ∑ a, cutScore S n k a ω f = 0 := by
  have hN : 0 < population n := by unfold population; positivity
  unfold cutScore
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,
    sum_seedControl,← sum_familyLive,div_mul_cancel₀ _ hN.ne',sub_self]

theorem cutScore_conditional (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    cutScore S n k a ω f - S.liveMean n ω k f * cutScore S n k a ω (fun _ => 1) =
      familyLive S n k a ω f - S.liveMean n ω k f * familyLiveCount S n k a ω := by
  rw [cutScore_one,cutScore]
  ring

theorem measurable_cutScore (n k : ℕ) (a : Label n) (hf : Measurable f) :
    Measurable (fun ω => cutScore S n k a ω f) :=
  (measurable_familyLive S n k a hf).sub ((measurable_scheduled_liveMean S hf n k).mul
    ((measurable_seedControl S n k a).mono ((completedFiltration M.toSamplerData n).le _) le_rfl))

theorem cutScore_bound (hH : 0 ≤ H) (n k : ℕ) (hk : k ≤ completed n H)
    (a : Label n) (ω : Noise M.toSamplerData n) (bf : ∀ x, |f x| ≤ C) :
    |cutScore S n k a ω f| ≤ (2+2*H)*C*familyRecordCount S n k a ω := by
  have hC := (abs_nonneg _).trans (bf 0)
  unfold cutScore
  apply (abs_sub ..).trans
  rw [abs_mul]
  have h1 := (familyLive_bound S n k a ω bf).trans
    (mul_le_mul_of_nonneg_left (familyLiveCount_le_record S n k a ω) hC)
  exact (add_le_add h1 (mul_le_mul (abs_liveMean S bf n ω k) (seedControl_bound S hH n k hk a ω)
    (abs_nonneg _) hC)).trans_eq (by ring)

theorem seedControl_norm_le (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, |seedControl S n k a ω| ≤ population n + 2*k := by
  induction k with
  | zero => simp [seedControl_zero,Label,population]
  | succ k ih =>
    simp_rw [seedControl_succ]
    apply (Finset.sum_le_sum fun _ _ => abs_add_le ..).trans
    rw [Finset.sum_add_distrib,Nat.cast_succ]
    exact (add_le_add ih (seedInnovation_l1 S n k ω)).trans_eq (by ring)

theorem cutScore_step (hH : 0 ≤ H) (n k : ℕ) (hk : k ≤ completed n H)
    (ω : Noise M.toSamplerData n) (bf : ∀ x, |f x| ≤ C) :
    ∑ a, |cutScore S n (k+1) a ω f - cutScore S n k a ω f| ≤ 2*((3+2*H)*C) := by
  have hN : 0 < population n := by unfold population; positivity
  have hC := (abs_nonneg _).trans (bf 0)
  have hlo : (k:ℝ) ≤ population n * H :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hN.le hH))
  have hF : ∑ a, |familyLive S n (k+1) a ω f - familyLive S n k a ω f| ≤ 2*C := by
    simpa using familyLive_l1 S n ω k.le_succ bf
  have hm : |S.liveMean n ω (k+1) f - S.liveMean n ω k f| ≤ 2*C / population n := by
    rw [← sum_familyLive,← sum_familyLive,← sub_div,← Finset.sum_sub_distrib,
      abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans hF) hN.le
  have hs a : |cutScore S n (k+1) a ω f - cutScore S n k a ω f| ≤
      |familyLive S n (k+1) a ω f - familyLive S n k a ω f| +
      C * |seedInnovation S n k a ω| + (2*C / population n) * |seedControl S n k a ω| := by
    rw [show cutScore S n (k+1) a ω f - cutScore S n k a ω f =
      (familyLive S n (k+1) a ω f - familyLive S n k a ω f -
      S.liveMean n ω (k+1) f * seedInnovation S n k a ω) -
      (S.liveMean n ω (k+1) f - S.liveMean n ω k f) * seedControl S n k a ω by
        rw [cutScore,cutScore,seedControl_succ]; ring]
    apply (abs_sub ..).trans
    apply add_le_add ((abs_sub ..).trans (add_le_add le_rfl ?_))
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_liveMean S bf n ω _) (abs_nonneg _)
  apply (Finset.sum_le_sum fun a _ => hs a).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hq := (seedControl_norm_le S n k ω).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 2)))
  apply (add_le_add (add_le_add hF (mul_le_mul_of_nonneg_left (seedInnovation_l1 S n k ω) hC))
    (mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*C/population n by positivity))).trans_eq
  field_simp
  ring

theorem g3Observed_cut (hH : 0 ≤ H) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    ∃ B, G3Observed S H (fun n k a ω => cutScore S n k a ω f) B := by
  have hc := (abs_nonneg _).trans (bf 0)
  refine ⟨(3+2*H)*C,by positivity,fun n k _ a => measurable_cutScore S n k a hf,?_,
    fun n k hk ω => cutScore_step S hH n k hk.le ω bf⟩
  intro n k hk a ω
  exact (cutScore_bound S hH n k hk a ω bf).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hc)
    (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1))

end ParticleReview
