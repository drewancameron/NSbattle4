module

public import ParticleOscillation
public import ParticleTotalMoments
public import ParticleFamilyLive

/-! # T2. A uniform modulus for the actual completed signed total

The exact-width G5.55 comparison leaves the fixed historical record, an
integral and a deterministic mesh error. G5.63–65 give a random Lipschitz
bound for the integral even when the live mark is only Borel.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {H : ℝ}

private theorem oscillation_primitive
    (g : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ)
    (hi : ∀ n ω (t : ClockInterval H), IntervalIntegrable (g n ω) volume 0 t)
    (C : ℝ) (hC : ∀ n, ∃ Z : Noise M.toSamplerData n → ℝ,
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ C ∧
      ∀ ω (t : ClockInterval H), |g n ω t| ≤ Z ω) :
    OscillationBound M H (fun n ω t => ∫ s in 0..t, g n ω s) := by
  intro ε hε
  have hpos : 0 < |C| + 1 := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos hε hpos)] with δ hδ
  apply Eventually.of_forall
  intro n
  obtain ⟨Z,hZ,hb,hg⟩ := hC n
  refine ⟨δ • Z,hZ.const_smul _,?_,fun ω s t hst => ?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hδ.1.le]
    exact (mul_le_mul_of_nonneg_left (hb.trans
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) hδ.1.le).trans
      ((le_div_iff₀ hpos).mp hδ.2.le)
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left (hi n ω s) (hi n ω t),
    ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := Z ω) ?_).trans
  · rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hst.le ((abs_nonneg _).trans (hg ω t))
  intro x hx
  exact hg ω ⟨x,le_trans (le_min t.2.1 s.2.1) hx.1.le,hx.2.trans (max_le t.2.2 s.2.2)⟩

variable (S : RefreshSchedule M) {f : Point d → ℝ} {C : ℝ}

/-- Exact event widths and the live remainder form convex weights on a run. -/
theorem abs_gridTotal (bf : ∀ x, |f x| ≤ C) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |gridTotal S f n ω k| ≤ C := by
  have hw : 0 ≤ remainingWeight n k := (Real.exp_pos _).le
  have hsum : |∑ j ∈ Finset.range k, eventWeight n (j+1) * f (S.deleted n ω (j+1))| ≤
      (1 - remainingWeight n k) * C := by
    rw [← sum_eventWeight,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul,abs_of_pos (eventWeight_succ_pos n j)]
    exact mul_le_mul_of_nonneg_left (bf _) (eventWeight_succ_pos n j).le
  unfold gridTotal
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hw]
  exact (add_le_add hsum (mul_le_mul_of_nonneg_left (abs_liveMean S bf n ω k) hw)).trans_eq
    (by ring)

theorem continuousWithinAt_totalFluctuation (f : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    ContinuousWithinAt (fun s => totalFluctuation S n ω s f) (Ici t) t := by
  have h : Tendsto (fun s => totalAt S s f n ω) (𝓝[≥] t) (𝓝 (totalAt S t f n ω)) :=
    tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
      congrArg (gridTotal S f n ω) hs.symm)
  exact (h.sub_const _).const_mul _

theorem totalFluctuation_bound (bf : ∀ x, |f x| ≤ C) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    |totalFluctuation S n ω t f| ≤ Real.sqrt (population n) * (C + |∫ x, f x ∂M.prior|) := by
  rw [totalFluctuation,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_gridTotal S bf n ω (completed n t)) le_rfl)) (Real.sqrt_nonneg _)

/-- Fixed historical record and integrated live contribution with the exact
post-replacement convention. The remainder is bounded by 3C/√N uniformly,
so the terminal partial cell receives the same control as a complete one. -/
theorem total_oscillation (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    OscillationBound M H (fun n ω t => totalFluctuation S n ω t f) := by
  let X := fun n ω t => S.centeredRecord n ω t f
  let V := fun n ω t => markedLiveFluctuation S n ω t f
  let g := fun n ω t => r t * (X n ω t - V n ω t)
  let R := fun n ω t => totalFluctuation S n ω t f -
    (r t * X n ω t + ∫ s in 0..t, g n ω s)
  have hc := (abs_nonneg _).trans (bf 0)
  have hX (n ω) (t : ClockInterval H) : |X n ω t| ≤ supError H (X n) ω := by
    apply le_ciSup (f := fun s : ClockInterval H => |X n ω s|) _ t
    refine ⟨2*Real.sqrt (population n)*(1+H)*C,forall_mem_range.mpr fun s => ?_⟩
    exact (S.abs_centeredRecord_le n ω s.2.1 hf bf).trans (by gcongr; exact s.2.2)
  have hV (n ω) (t : ClockInterval H) : |V n ω t| ≤ supError H (V n) ω := by
    apply le_ciSup (f := fun s : ClockInterval H => |V n ω s|) _ t
    refine ⟨Real.sqrt (population n)*(C+C),forall_mem_range.mpr fun s => ?_⟩
    rw [show V n ω s = markedLiveFluctuation S n ω s f from rfl,markedLiveFluctuation,
      abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (abs_liveMean S bf n ω _)
      (abs_fluidLiveMean M s.2.1 bf))) (Real.sqrt_nonneg _)
  obtain ⟨A,_,hA⟩ := S.centeredRecord_sup_moment hrev 2 (by decide) hH
  obtain ⟨D,hD⟩ := live_sup_moment_order_borel S hrev hH 2 (by decide) C
  have hx (n) : MemLp (supError H (X n)) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (X n)) 2 (runLaw M.toSamplerData n) ≤ A*C := by
    simpa only [Nat.cast_ofNat] using hA n hf bf
  have hv (n) : MemLp (supError H (V n)) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (V n)) 2 (runLaw M.toSamplerData n) ≤ D := by
    simpa only [V,markedLiveFluctuation,Nat.cast_ofNat] using hD hf bf n
  have hfix : OscillationBound M H X := by
    intro ε hε
    filter_upwards [S.fixedRecord_timeModulus_lpNorm hrev hH hf ⟨C,bf⟩ hε] with δ hδ
    exact Eventually.of_forall fun n => ⟨_,(hδ n).1,(hδ n).2,fun ω _ _ hst =>
      dist_le_timeModulus (continuousPath_bounded (S.fixedRecordPath n hH hf ⟨C,bf⟩ ω)) hst⟩
  have hmul := hfix.weight (show Continuous r from
    Real.continuous_exp.comp continuous_neg).continuousOn
    ⟨A*C,fun n => ⟨_,(hx n).1,(hx n).2,hX n⟩⟩
  have hint : OscillationBound M H (fun n ω t => ∫ s in 0..t, g n ω s) := by
    apply oscillation_primitive g
      (fun n ω t => (marked_completed_projection S n ω hf bf t.2.1).1) (A*C+D)
    intro n
    refine ⟨_,(hx n).1.add (hv n).1,(lpNorm_add_le (hx n).1 (by norm_num)).trans
      (add_le_add (hx n).2 (hv n).2),fun ω t => ?_⟩
    unfold g
    rw [abs_mul,abs_of_pos (show 0 < r t from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1))).trans
      ((abs_sub ..).trans (add_le_add (hX n ω t) (hV n ω t)))
  have hR : OscillationBound M H R := by
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have ht := (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop (3*C)
    intro ε hε
    apply Eventually.of_forall
    intro δ
    filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn
    have hem (ω) (t : ClockInterval H) : |R n ω t| ≤ ε/2 :=
      (marked_completed_projection S n ω hf bf t.2.1).2.trans hn.le
    refine ⟨fun _ => ε,memLp_const _,by simp [Real.norm_of_nonneg hε.le],fun ω s t _ => ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub ..).trans ((add_le_add (hem ω s) (hem ω t)).trans_eq (add_halves _))
  simpa only [R,sub_add_cancel] using hR.add (hmul.add hint)

theorem total_modulus_lpNorm (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      let X := fun ω => timeModulus (fun t : ClockInterval H => totalFluctuation S n ω t f) δ
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε :=
  (total_oscillation S hrev hH hf bf).timeModulus_lpNorm hH
    (fun n t _ => ((measurable_totalAt S t hf n).sub_const _).const_mul _)
    (fun n ω t _ => continuousWithinAt_totalFluctuation S f n ω t)
    (fun n ω => ⟨_,fun t => totalFluctuation_bound S bf n ω t⟩) hε

end ParticleReview
