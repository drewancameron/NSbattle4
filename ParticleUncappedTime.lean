module

public import ParticleUncappedLaw

/-! # A3. Moments of genuine uncapped times under a separate tail condition

Fix a finite list of reports. For each uncapped time assume almost sure
clearance in every row and uniform integer Lᵖ bounds on J/N², where J
is its first successful event. In particular, clearance by event N²
suffices. The reported time remains J/N.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

private theorem uncappedTime_at_first (q : Report d H) (hq : q.kind = .threshold 0)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hc : ∃ j, S.currentMass n ω j < r q.time) :
    ∃ j, S.currentMass n ω j < r q.time ∧ (∀ k < j, r q.time ≤ S.currentMass n ω k) ∧
      uncappedStatistic S q n ω = j / population n := by
  obtain ⟨j,hj,hs,he⟩ := firstStrictValue_first n q.time (S.currentMass n ω)
    (fun j => S.liveMean n ω j q.mark) 0 hc
  refine ⟨j,hj,hs,?_⟩
  rw [uncappedStatistic,hq]
  exact he

/-- A rowwise bound by N² events gives all the required tail moments
with constant one. The successful event can be the very last index. -/
theorem uncappedTail_of_bound (q : Report d H) (hq : q.kind = .threshold 0)
    (hfinite : ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j ≤ (n+2)^2, S.currentMass n ω j < r q.time) :
    ∀ k : ℕ, 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ω => uncappedStatistic S q n ω / population n
      MemLp X k (runLaw M.toSamplerData n) ∧ lpNorm X k (runLaw M.toSamplerData n) ≤ D := by
  intro k hk
  refine ⟨1,?_⟩
  intro n X
  let μ := runLaw M.toSamplerData n
  have hm : Measurable X := by
    unfold X uncappedStatistic
    rw [hq]
    exact (measurable_firstStrictValue n q.time (S.measurable_currentMass n)
      (fun j => measurable_scheduled_liveMean S q.measurable n j) 0).div_const _
  have he : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (fun _ => (1:ℝ)) ω := by
    filter_upwards [hfinite n] with ω hω
    obtain ⟨j,hj,hs⟩ := hω
    obtain ⟨i,_,hmin,hi⟩ := uncappedTime_at_first S q hq n ω ⟨j,hs⟩
    have hij : i ≤ j := le_of_not_gt fun h => hs.not_ge (hmin j h)
    have hN : 0 < population n := by unfold population; positivity
    unfold X
    rw [hi,div_div,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    apply (Nat.cast_le.mpr (hij.trans hj)).trans
    unfold population
    push_cast
    exact (sq _).le
  have h1 : MemLp (fun _ => (1:ℝ)) k μ := memLp_const _
  refine ⟨h1.mono' hm.aestronglyMeasurable he, ?_⟩
  apply (ENNReal.toReal_mono h1.eLpNorm_ne_top
    (eLpNorm_mono_ae_real hm.aestronglyMeasurable he)).trans
  rw [toReal_eLpNorm,lpNorm_const' (by positivity) (by simp)]
  simp

private theorem uncappedTime_bound (q : Report d H) (hq : q.kind = .threshold 0)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hc : ∃ j, S.currentMass n ω j < r q.time) :
    |uncappedValue S q n ω - reportValue S q n ω| ≤
      1 / (r q.time - r H)^4 / Real.sqrt (population n) *
        (‖S.scaledCurrentCutoffSup n H ω‖^4 * (uncappedStatistic S q n ω / population n)) := by
  have ht := q.interior 0 hq
  have hr : 0 < r q.time - r H := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg ht))
  have hN : 0 < population n := by unfold population; positivity
  have hs := Real.sqrt_pos.mpr hN
  obtain ⟨j,hj,_,hu⟩ := uncappedTime_at_first S q hq n ω hc
  have hp : 0 ≤ uncappedStatistic S q n ω := by rw [hu]; positivity
  by_cases hm : r q.time ≤ S.currentMass n ω (completed n H)
  · have hgap := miss_le_cutoffSup S q.time.2.1 ht n ω hm
    have hle : hit S H q.time n ω ≤ j :=
      le_of_not_gt fun h => hj.not_ge ((lt_hit_iff S H q.time n ω j).mp h).2
    have hv : 0 ≤ statistic S q n ω ∧ statistic S q n ω ≤ uncappedStatistic S q n ω := by
      rw [hu,statistic,hq]
      change 0 ≤ (hit S H q.time n ω : ℝ) / population n ∧
        (hit S H q.time n ω : ℝ) / population n ≤ j / population n
      exact ⟨by positivity,div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hN.le⟩
    rw [uncappedValue,reportValue_eq,← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hs,
      abs_of_nonneg (sub_nonneg.mpr hv.2)]
    calc
      _ ≤ Real.sqrt (population n) * uncappedStatistic S q n ω :=
        mul_le_mul_of_nonneg_left (sub_le_self _ hv.1) hs.le
      _ = 1 / (r q.time-r H)^4 / Real.sqrt (population n) *
          ((Real.sqrt (population n) * (r q.time-r H))^4 *
            (uncappedStatistic S q n ω / population n)) := by
        field_simp
        rw [Real.sq_sqrt hN.le,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hgap.trans (le_abs_self _)) 4)
          (by positivity)) (by positivity)
  · rw [uncappedValue_agrees S q n ω (fun _ _ => lt_of_not_ge hm),sub_self,abs_zero]
    positivity

private theorem fourth_mul_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Q : Ω → ℝ} {k : ℕ} {B D : ℝ}
    (hm : MemLp Q (↑(4*(2*k):ℕ)) μ) (hu : lpNorm Q (↑(4*(2*k):ℕ)) μ ≤ B)
    (hx : MemLp X (↑(2*k:ℕ)) μ) (hd : lpNorm X (↑(2*k:ℕ)) μ ≤ D) :
    let Z := (fun ω => ‖Q ω‖^4) • X
    MemLp Z k μ ∧ lpNorm Z k μ ≤ B^4 * D := by
  intro Z
  let F := fun ω => ‖Q ω‖^4
  have he : eLpNorm F (↑(2*k:ℕ)) μ = eLpNorm Q (↑(4*(2*k):ℕ)) μ ^ 4 := by
    have h := eLpNorm_norm_rpow (p := ↑(2*k:ℕ)) Q hm.aestronglyMeasurable
      (by norm_num : 0 < ((4 : ℕ) : ℝ))
    simp only [Real.rpow_natCast, ENNReal.ofReal_natCast, ENNReal.rpow_natCast] at h
    simpa only [F,Nat.cast_mul,Nat.cast_ofNat,mul_comm ((2:ENNReal)*k)] using h
  have hF : MemLp F (↑(2*k:ℕ)) μ := by
    unfold MemLp
    rw [he,show 4 = 2+2 by rfl,pow_add,sq]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hm hm) (ENNReal.mul_lt_top hm hm)
  have hB : lpNorm F (↑(2*k:ℕ)) μ ≤ B^4 := by
    rw [← toReal_eLpNorm,he,ENNReal.toReal_pow,toReal_eLpNorm]
    exact pow_le_pow_left₀ lpNorm_nonneg hu _
  let : ENNReal.HolderTriple (↑(2*k:ℕ)) (↑(2*k:ℕ)) (↑k) := by
    constructor
    rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
      ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]
  refine ⟨hF.smul hx,?_⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ↑(2*k:ℕ)) (q := ↑(2*k:ℕ)) (r := ↑k)
    hF.aestronglyMeasurable hx.aestronglyMeasurable
  rw [← toReal_eLpNorm]
  apply (ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_ne_top hx.eLpNorm_ne_top) h).trans
  rw [ENNReal.toReal_mul,toReal_eLpNorm,toReal_eLpNorm]
  exact mul_le_mul hB hd lpNorm_nonneg (by positivity)

/-- Under the separate time hypotheses, the same O(N⁻¹ᐟ²) comparison
holds on every coordinate. On the miss event the fourth power of the
scaled cutoff deviation absorbs N², and Hölder uses order 2k of J/N². -/
theorem uncappedTime_gap (hrev : S.Reversible) (q : Report d H)
    (hfinite : q.kind = .threshold 0 → ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r q.time)
    (htail : q.kind = .threshold 0 → ∀ k : ℕ, 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ω => uncappedStatistic S q n ω / population n
      MemLp X k (runLaw M.toSamplerData n) ∧ lpNorm X k (runLaw M.toSamplerData n) ≤ D)
    (k : ℕ) (hk : 0 < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n,
      let X := fun ω => uncappedValue S q n ω - reportValue S q n ω
      MemLp X k (runLaw M.toSamplerData n) ∧
        lpNorm X k (runLaw M.toSamplerData n) ≤ D / Real.sqrt (population n) := by
  by_cases hq : q.kind = .threshold 0
  case neg => exact uncapped_gap S hrev q hq k hk
  obtain ⟨D,hD⟩ := htail hq (2*k) (by omega)
  have hD0 := lpNorm_nonneg.trans (hD 0).2
  obtain ⟨B,hB,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev (4*(2*k)) (by omega)
    (q.time.2.1.trans q.time.2.2)
  have hr : 0 < r q.time - r H :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg (q.interior 0 hq)))
  let K := 1 / (r q.time-r H)^4
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K * (B^4 * D),by positivity,?_⟩
  intro n X
  let μ := runLaw M.toSamplerData n
  let Q := S.scaledCurrentCutoffSup n H
  let T := fun ω => uncappedStatistic S q n ω / population n
  let Z := (fun ω => ‖Q ω‖^4) • T
  let c := K / Real.sqrt (population n)
  have hc : 0 ≤ c := by unfold c; positivity
  obtain ⟨hm,hu,_⟩ := hQ n
  obtain ⟨hZ,hb⟩ := fourth_mul_bound hm hu (hD n).1 (hD n).2
  have henv : MemLp (c • Z) k μ := hZ.const_smul c
  have hdom : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ (c • Z) ω := by
    filter_upwards [hfinite hq n] with ω hω
    exact uncappedTime_bound S q hq n ω hω
  have hmX : AEStronglyMeasurable X μ :=
    ((measurable_uncappedValue S q n).sub (measurable_reportValue S q n)).aestronglyMeasurable
  refine ⟨henv.mono' hmX hdom,?_⟩
  apply (ENNReal.toReal_mono henv.eLpNorm_ne_top (eLpNorm_mono_ae_real hmX hdom)).trans
  rw [toReal_eLpNorm,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (div_mul_eq_mul_div _ _ _)

/-- Full uncapped joint law including time entries. The extra hypotheses
apply only to those entries. The moment scale J/N² in the hypotheses is
weaker than uniform bounds on the actual times J/N. -/
theorem uncappedTimeJointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hfinite : ∀ i, (Q i).kind = .threshold 0 → ∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ∃ j, S.currentMass n ω j < r (Q i).time)
    (htail : ∀ i, (Q i).kind = .threshold 0 → ∀ k : ℕ, 0 < k → ∃ D : ℝ, ∀ n,
      let X := fun ω => uncappedStatistic S (Q i) n ω / population n
      MemLp X k (runLaw M.toSamplerData n) ∧ lpNorm X k (runLaw M.toSamplerData n) ≤ D) :
    let G := multivariateGaussian 0 (reportCov S Q)
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => uncappedValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ω => ∏ a, uncappedValue S (Q (j a)) n ω) (runLaw M.toSamplerData n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ω, ∏ a, uncappedValue S (Q (j a)) n ω ∂runLaw M.toSamplerData n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (uncappedStatistic S (Q i) n) 2 (runLaw M.toSamplerData n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, uncappedStatistic S (Q i) n ω ∂runLaw M.toSamplerData n) - target M (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (uncappedStatistic S (Q i) n)
      (uncappedStatistic S (Q j) n) (runLaw M.toSamplerData n))
      atTop (𝓝 (reportCov S Q i j))) := by
  refine jointCLT_of_rowL2 S hrev hH Q (fun n ω i => uncappedStatistic S (Q i) n ω)
    (fun n i => measurable_uncappedValue S (Q i) n) ?_ ?_ |>.imp_right ?_
  · intro i
    obtain ⟨D,_,hu⟩ := uncappedTime_gap S hrev (Q i) (hfinite i) (htail i) 2 (by decide)
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    refine ⟨fun n => (hu n).1, ?_⟩
    exact squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hu n).2)
      ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop D)
  · intro i k hk
    obtain ⟨D,hD,hu⟩ := uncappedTime_gap S hrev (Q i) (hfinite i) (htail i) k hk
    obtain ⟨B,hv⟩ := reportValue_moments S hrev (Q i) k hk
    refine ⟨D+B,?_⟩
    intro n X
    have hN : 1 ≤ Real.sqrt (population n) := Real.one_le_sqrt.mpr (by
      unfold population
      linarith [Nat.cast_nonneg (α := ℝ) n])
    have he : X =
        (fun ω => uncappedValue S (Q i) n ω - reportValue S (Q i) n ω) + reportValue S (Q i) n :=
      funext fun _ => (sub_add_cancel _ _).symm
    rw [he]
    exact ⟨(hu n).1.add (hv n).1, (lpNorm_add_le (hu n).1 (by exact_mod_cast hk)).trans
      (add_le_add ((hu n).2.trans (div_le_self hD hN)) (hv n).2)⟩
  · rintro ⟨hw,hm,hl⟩
    exact ⟨hw,hm.mixed,hl.memLp,hl.bias,hl.covariance⟩

end ParticleReview
