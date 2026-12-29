module

public import ParticleLateRate

/-! # A single root-population bound over the whole Gaussian run

Keep the supremum over all completed events inside the row norm. The
mark is fixed outside this norm. Truncation uses exact remaining mass
and can depend on the row, with no upper limit on the observation. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {B : ℝ}

private theorem prefix_le (S : RefreshSchedule M) (bf : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (l : ℕ) {i : ℕ} (hi : i ≤ completed n l) :
    |Real.sqrt (population n) * (gridTotal S f n ω i - ∫ x, f x ∂M.prior)| ≤
      |supError l (fun ω t => totalFluctuation S n ω t f) ω| := by
  have hn : 0 < population n := by unfold population; positivity
  have hiH : (i:ℝ) / population n ≤ l := by
    rw [div_le_iff₀ hn,mul_comm]
    exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))
  let t : ClockInterval l := ⟨i / population n,by positivity,hiH⟩
  have hs : BddAbove (range fun t : ClockInterval l => |totalFluctuation S n ω t f|) :=
    ⟨_,forall_mem_range.mpr fun u => totalFluctuation_bound S bf n ω u⟩
  apply le_trans _ ((le_ciSup hs t).trans (le_abs_self _))
  change _ ≤ |Real.sqrt (population n) *
    (gridTotal S f n ω (completed n (i / population n)) - ∫ x, f x ∂M.prior)|
  rw [completed_grid]

/-- All deterministic bounded Borel tests have the same bound for a
given envelope. The pointwise majorant may depend on the test. -/
theorem gaussian_allTotal_root (M : Model d) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      L2Cap (runLaw M.toSamplerData n) (fun ω => ⨆ i : ℕ,
        |Real.sqrt (population n) *
          (gridTotal (.gaussian M) f n ω i - ∫ x, f x ∂M.prior)|) C := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨D,hD,hd⟩ := gaussian_late_rate M B
  obtain ⟨l,hl⟩ := hd.exists
  obtain ⟨A,hA,ha⟩ := horizon_total S (RefreshSchedule.gaussian_reversible M) 2 (by decide) B
  refine ⟨1 + (D * Real.exp (-(l:ℝ)/2) + A * Real.exp ((recordExponent M - 1) * l)),
    by positivity,?_⟩
  intro n f hf bf
  let q := Real.sqrt (population n)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have ht : Tendsto (fun K => q * (2*B*remainingWeight n K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*B)).const_mul q
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop (completed n l)).and
    (ht.eventually_lt_const zero_lt_one)).exists
  have hp := ha l n hf bf
  norm_num only [Nat.cast_ofNat] at hp
  apply ((L2Cap.const _ zero_le_one).add ((hl n K hf bf).add
    (L2Cap.of_norm hp.1 hp.2))).upper
  intro ω
  apply ciSup_le
  intro i
  let T := gridTotal S f n ω
  let m := ∫ x, f x ∂M.prior
  have htr : |q * (T i - T (min i K))| ≤ 1 := by
    rcases le_total i K with h|h
    · simp [min_eq_left h]
    rw [min_eq_right h,abs_mul,abs_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left (gridTotal_tail S bf n ω h) hq).trans hsmall.le
  change |q * (T i - m)| ≤ _
  rw [show q * (T i - m) = q * (T i - T (min i K)) + q * (T (min i K) - m) by ring]
  refine (abs_add_le ..).trans (add_le_add htr ?_)
  rcases le_total (min i K) (completed n l) with hi|hi
  · exact (prefix_le S bf ω l hi).trans (le_add_of_nonneg_left
      ((abs_nonneg _).trans (le_lateGap S bf ω le_rfl hK)))
  rw [show q * (T (min i K) - m) = q * (T (min i K) - T (completed n l)) +
      q * (T (completed n l) - m) by ring]
  exact (abs_add_le ..).trans (add_le_add (le_lateGap S bf ω hi (min_le_right i K))
    (prefix_le S bf ω l le_rfl))

/-- The event selector need not be measurable for this pointwise bound. -/
theorem gaussian_allTotal_index (M : Model d) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ k : Noise M.toSamplerData n → ℕ,
      L2Cap (runLaw M.toSamplerData n) (fun ω => |Real.sqrt (population n) *
        (gridTotal (.gaussian M) f n ω (k ω) - ∫ x, f x ∂M.prior)|) C := by
  obtain ⟨C,hC,hc⟩ := gaussian_allTotal_root M B
  refine ⟨C,hC,fun n k => (hc n hf bf).upper fun ω => ?_⟩
  apply le_ciSup_of_le _ (k ω)
  · exact le_rfl
  refine ⟨Real.sqrt (population n) * (B + |∫ x, f x ∂M.prior|),forall_mem_range.mpr fun i => ?_⟩
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_gridTotal _ bf n ω i) le_rfl)) (Real.sqrt_nonneg _)

end ParticleReview.Shrinking
