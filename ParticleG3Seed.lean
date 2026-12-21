module

public import ParticleFamilyRecord

/-! # G3. The centred parent choice

For event k+1 the order is known, so each surviving label contributes
1/(N-1) to its family's probability of supplying the seed. The control starts
with one coordinate for each founder. Extinction leaves past increments intact.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def seedShare (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  familySurvivorCount S n k a ω / (n+1:ℝ)

def seedInnovation (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  familyIncrement S n k a ω - seedShare S n k a ω

def seedControl (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) : ℝ :=
  1 + ∑ j ∈ Finset.range k, seedInnovation S n j a ω

theorem seedControl_zero (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    seedControl S n 0 a ω = 1 := by simp [seedControl]

theorem seedControl_succ (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    seedControl S n (k+1) a ω = seedControl S n k a ω + seedInnovation S n k a ω := by
  simp only [seedControl, Finset.sum_range_succ, add_assoc]

theorem seedControl_eq (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    seedControl S n k a ω = familyRecordCount S n k a ω -
      ∑ j ∈ Finset.range k, seedShare S n j a ω := by
  simp only [seedControl,seedInnovation,familyRecordCount,Finset.sum_sub_distrib,add_sub_assoc]

theorem measurable_seedShare (n k : ℕ) (a : Label n) :
    Measurable[deletionSigma M.toSamplerData n k] (seedShare S n k a) :=
  (measurable_of_countable (fun v : Fin (n+1) → Label n =>
    (∑ j, if v j = a then (1:ℝ) else 0) / (n+1:ℝ))).comp (measurable_survivorFamily S n k)

theorem measurable_seedInnovation (n k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (seedInnovation S n k a) :=
  (measurable_familyIncrement S n k a).sub ((measurable_seedShare S n k a).mono
    (deletionSigma_le_completed_succ M.toSamplerData n k) le_rfl)

theorem measurable_seedControl (n k : ℕ) (a : Label n) :
    Measurable[completedFiltration M.toSamplerData n k] (seedControl S n k a) := by
  refine Measurable.const_add (Finset.measurable_fun_sum _ fun j hj => ?_) _
  exact (measurable_seedInnovation S n j a).mono
    ((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hj)) le_rfl

theorem sum_seedShare (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, seedShare S n k a ω = 1 := by
  unfold seedShare familySurvivorCount
  rw [← Finset.sum_div, Finset.sum_comm]
  simp [div_self (by positivity : (n+1:ℝ) ≠ 0)]

theorem sum_seedInnovation (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, seedInnovation S n k a ω = 0 := by
  simp [seedInnovation,Finset.sum_sub_distrib,sum_seedShare,familyIncrement]

theorem sum_seedControl (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, seedControl S n k a ω = population n := by
  induction k with
  | zero => simp [seedControl_zero,Label,population]
  | succ k ih => simp only [seedControl_succ,Finset.sum_add_distrib,ih,sum_seedInnovation,add_zero]

theorem seedShare_nonneg (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    0 ≤ seedShare S n k a ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)

theorem seedShare_le_one (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    seedShare S n k a ω ≤ 1 :=
  (Finset.single_le_sum (fun b _ => seedShare_nonneg S n k b ω)
    (Finset.mem_univ a)).trans_eq (sum_seedShare S n k ω)

theorem seedShare_le (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    seedShare S n k a ω ≤ familyRecordCount S n k a ω / (n+1:ℝ) :=
  div_le_div_of_nonneg_right ((familySurvivorCount_le_live S n k a ω).trans
    (familyLiveCount_le_record S n k a ω)) (by positivity)

theorem seedInnovation_bound (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    |seedInnovation S n k a ω| ≤ 1 := by
  obtain ⟨hl,hu⟩ := familyIncrement_bounds S n k a ω
  unfold seedInnovation
  exact abs_le.mpr ⟨by linarith [seedShare_le_one S n k a ω],
    (sub_le_self _ (seedShare_nonneg S n k a ω)).trans hu⟩

/-- The conditional expectation uses the completed history and current order.
No assumption on the transition schedule is required. -/
theorem condExp_seedInnovation (n k : ℕ) (a : Label n) :
    (runLaw M.toSamplerData n)[seedInnovation S n k a | deletionSigma M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] 0 := by
  have hc := (completedFiltration M.toSamplerData n).le (k+1)
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans hc
  have hI : Integrable (familyIncrement S n k a) (runLaw M.toSamplerData n) := by
    refine Integrable.of_bound ((measurable_familyIncrement S n k a).mono hc le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun ω => ?_)
    obtain ⟨hl,hu⟩ := familyIncrement_bounds S n k a ω
    exact (Real.norm_of_nonneg hl).trans_le hu
  have hP : Integrable (seedShare S n k a) (runLaw M.toSamplerData n) :=
    Integrable.of_bound ((measurable_seedShare S n k a).mono hm le_rfl).aestronglyMeasurable
      1 (ae_of_all _ fun ω => (Real.norm_of_nonneg (seedShare_nonneg S n k a ω)).trans_le
        (seedShare_le_one S n k a ω))
  refine (condExp_sub hI hP (deletionSigma M.toSamplerData n k)).trans ?_
  rw [condExp_of_stronglyMeasurable hm (measurable_seedShare S n k a).stronglyMeasurable hP]
  filter_upwards [condExp_familyIncrement S n k a] with ω hω
  exact sub_eq_zero.mpr hω

theorem seedInnovation_l1 (n k : ℕ) (ω : Noise M.toSamplerData n) :
    ∑ a, |seedInnovation S n k a ω| ≤ 2 := by
  have hs (a) : |seedInnovation S n k a ω| ≤ familyIncrement S n k a ω + seedShare S n k a ω :=
    (abs_sub ..).trans_eq (by rw [abs_of_nonneg (familyIncrement_bounds S n k a ω).1,
      abs_of_nonneg (seedShare_nonneg S n k a ω)])
  apply (Finset.sum_le_sum (fun a _ => hs a)).trans_eq
  simp [Finset.sum_add_distrib,sum_seedShare,familyIncrement]
  norm_num

theorem seedControl_l1 (n : ℕ) (ω : Noise M.toSamplerData n) {k l : ℕ} (hkl : k ≤ l) :
    ∑ a, |seedControl S n l a ω - seedControl S n k a ω| ≤ 2*((l:ℝ)-k) := by
  induction l, hkl using Nat.le_induction with
  | base => simp
  | succ l _ ih =>
    have h a := abs_add_le (seedControl S n l a ω - seedControl S n k a ω)
      (seedInnovation S n l a ω)
    simp_rw [seedControl_succ S n l, add_sub_right_comm]
    apply (Finset.sum_le_sum (fun a _ => h a)).trans
    rw [Finset.sum_add_distrib,Nat.cast_succ]
    exact (add_le_add ih (seedInnovation_l1 S n l ω)).trans_eq (by ring)

theorem seedControl_bound {H : ℝ} (hH : 0 ≤ H) (n k : ℕ) (hk : k ≤ completed n H)
    (a : Label n) (ω : Noise M.toSamplerData n) :
    |seedControl S n k a ω| ≤ (1+2*H)*familyRecordCount S n k a ω := by
  let D := familyRecordCount S n k a ω
  have hd : 0 ≤ D := zero_le_one.trans (familyRecordCount_bounds S n k a ω).1
  have hN : 0 ≤ population n := by unfold population; positivity
  have hh : (k:ℝ) ≤ population n * H :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hN hH))
  have hdiv : (k:ℝ)/(n+1:ℝ) ≤ 2*H := by
    rw [div_le_iff₀ (by positivity)]
    apply hh.trans
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH]
  have hs : ∑ j ∈ Finset.range k, seedShare S n j a ω ≤ 2*H*D := by
    refine (Finset.sum_le_sum (g := fun _ => D/(n+1:ℝ)) fun j hj => (seedShare_le S n j a ω).trans
      (div_le_div_of_nonneg_right (familyRecordCount_mono S n a ω (Finset.mem_range.mp hj).le)
        (by positivity))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hdiv hd
  rw [seedControl_eq]
  exact (abs_sub ..).trans (by
    rw [abs_of_nonneg hd, abs_of_nonneg (Finset.sum_nonneg fun j _ => seedShare_nonneg S n j a ω),
      add_mul,one_mul]
    exact add_le_add le_rfl hs)

end ParticleReview
