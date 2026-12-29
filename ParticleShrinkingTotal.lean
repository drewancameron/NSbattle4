module

public import ParticleTotalModulus

/-! # Uniform consistency of completed totals over the infinite run

The exact deletion widths telescope. Once the remaining volume is small,
all subsequent completed totals stay close to the current one, pathwise.
A fixed finite horizon therefore suffices for each accuracy, and its
moment bounds give every polynomial probability bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B ε : ℝ}

/-- The intervening deletion widths and the new remainder together weigh
exactly the old remainder. Both live means include the latest birth. -/
theorem gridTotal_tail (bf : ∀ x, |f x| ≤ B) (n : ℕ) (ω : Noise M.toSamplerData n)
    {j k : ℕ} (hjk : j ≤ k) :
    |gridTotal S f n ω k - gridTotal S f n ω j| ≤ 2 * B * remainingWeight n j := by
  have hd : |∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * f (S.deleted n ω (i+1))| ≤
      (remainingWeight n j - remainingWeight n k) * B := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul,abs_of_pos (eventWeight_succ_pos n i)]
        exact mul_le_mul_of_nonneg_left (bf _) (eventWeight_succ_pos n i).le
      _ = _ := by
        rw [← Finset.sum_mul,Finset.sum_Ico_eq_sub _ hjk,sum_eventWeight,sum_eventWeight]
        ring
  rw [Finset.sum_Ico_eq_sub _ hjk] at hd
  have hl (i) : |remainingWeight n i * S.liveMean n ω i f| ≤ remainingWeight n i * B := by
    have hw : 0 ≤ remainingWeight n i := (Real.exp_pos _).le
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (abs_liveMean S bf n ω i) hw
  rw [gridTotal,gridTotal,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add hd
    ((abs_sub ..).trans (add_le_add (hl k) (hl j)))).trans_eq (by ring))

theorem measurable_gridTotal (hf : Measurable f) (n k : ℕ) :
    Measurable (fun ω => gridTotal S f n ω k) := by
  have h := measurable_totalAt S (k / population n) hf n
  unfold totalAt at h
  rw [completed_grid] at h
  exact h

theorem measurableSet_gridTotal_deviation (hf : Measurable f) (ε : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ k, ε ≤ |gridTotal S f n ω k - ∫ x, f x ∂M.prior|} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_gridTotal S hf n k).sub_const _))

/-- Integer horizons avoid a fractional last cell for every population. -/
theorem remainingWeight_horizon (B : ℝ) (hε : 0 < ε) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n, 2 * B * remainingWeight n (completed n H) ≤ ε := by
  have hl : Tendsto (fun j : ℕ => 2 * B * Real.exp (-(j:ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (2 * B)
  obtain ⟨j,hj⟩ := (hl.eventually_lt_const hε).exists
  refine ⟨j,by positivity,fun n => ?_⟩
  have he : completed n j = (n+2)*j := by
    rw [completed,show population n * j = (↑((n+2)*j : ℕ) : ℝ) by simp [population],
      Nat.floor_natCast]
  rw [he,remainingWeight]
  push_cast
  rw [neg_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) + 2 ≠ 0)]
  exact hj.le

private theorem deviation_le_sup (bf : ∀ x, |f x| ≤ B) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (ht : 2 * B * remainingWeight n (completed n H) ≤ ε / 2)
    {k : ℕ} (he : ε ≤ |gridTotal S f n ω k - ∫ x, f x ∂M.prior|) :
    Real.sqrt (population n) * (ε / 2) ≤
      supError H (fun ω t => totalFluctuation S n ω t f) ω := by
  obtain ⟨i,hi,hg⟩ : ∃ i ≤ completed n H,
      ε / 2 ≤ |gridTotal S f n ω i - ∫ x, f x ∂M.prior| := by
    rcases le_total k (completed n H) with hk | hk
    · exact ⟨k,hk,by linarith [abs_nonneg (gridTotal S f n ω k - ∫ x, f x ∂M.prior)]⟩
    refine ⟨completed n H,le_rfl,?_⟩
    have h := abs_sub_le (gridTotal S f n ω k) (gridTotal S f n ω (completed n H))
      (∫ x, f x ∂M.prior)
    linarith [(gridTotal_tail S bf n ω hk).trans ht]
  have hn : 0 < population n := by unfold population; positivity
  have hiH : (i:ℝ) / population n ≤ H := by
    rw [div_le_iff₀ hn,mul_comm]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_nonneg hn.le hH))
  let t : ClockInterval H := ⟨i / population n,by positivity,hiH⟩
  have hs : BddAbove (range fun t : ClockInterval H => |totalFluctuation S n ω t f|) :=
    ⟨_,forall_mem_range.mpr fun u => totalFluctuation_bound S bf n ω u⟩
  apply le_trans _ (le_ciSup hs t)
  rw [totalFluctuation,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change ε / 2 ≤ |gridTotal S f n ω (completed n (i / population n)) - ∫ x, f x ∂M.prior|
  rwa [completed_grid]

/-- All finite event indices, including initialization, on one row.
The accuracy and the moment order are fixed before the population varies. -/
theorem gridTotal_uniform_bound (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k, ε ≤
        |gridTotal S f n ω k - ∫ x, f x ∂M.prior|} ≤ C / Real.sqrt (population n)^p := by
  have hr := half_pos hε
  obtain ⟨H,hH,ht⟩ := remainingWeight_horizon B hr
  obtain ⟨K,hm⟩ := total_sup_moments S hrev hH hf bf p hp
  have hK := lpNorm_nonneg.trans (hm 0).2
  refine ⟨K^p / (ε/2)^p,by positivity,?_⟩
  intro n
  let μ := runLaw M.toSamplerData n
  let X := supError H (fun ω t => totalFluctuation S n ω t f)
  let s := Real.sqrt (population n)
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hx : MemLp X p μ := (hm n).1
  have hlim : (∫ ω, ‖X ω‖ ^ p ∂μ) ≤ K^p := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hm n).2 p
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx.aestronglyMeasurable,
      ENNReal.toReal_natCast] at hh
    simp only [Real.rpow_natCast] at hh
    rwa [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'] at hh
  rw [le_div_iff₀ (pow_pos hs _),le_div_iff₀ (pow_pos hr _),mul_assoc,← mul_pow,mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (X ω)) p)
      (hx.integrable_norm_pow hp.ne') ((s*(ε/2))^p)).trans hlim)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨k,he⟩
  exact pow_le_pow_left₀ (by positivity : 0 ≤ s*(ε/2))
    ((deviation_le_sup S bf n ω hH (ht n) he).trans (le_abs_self _)) p

theorem gridTotal_uniform_lln (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ k, ε ≤
      |gridTotal S f n ω k - ∫ x, f x ∂M.prior|}) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := gridTotal_uniform_bound S hrev hf bf hε 1 (by decide)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  simp only [pow_one] at hC
  exact squeeze_zero (fun _ => measureReal_nonneg) hC
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)

end ParticleReview.Shrinking
