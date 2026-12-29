module

public import ParticleAdaptiveCutRaw
public import ParticleAdaptiveMovingModulus
public import ParticleAdaptiveBounds

/-! # G5.24. Jumps of the interpolated strict moving cut -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H c C : ℝ}

/-- The left value retains every record on the crossing shell. Take the limit
of the continuous weight times the mark separately for every label.
This also covers simultaneous crossings at a mesh knot or at H. -/
theorem tendsto_movingCut_recordAt_left (n : ℕ)
    (ω : Noise M.toSamplerData n) {f : Point d → ℝ}
    (t : ClockInterval H) :
    Tendsto (fun s : ClockInterval H => S.recordAt n ω s (cutTest M (r s) f))
      (𝓝[<] t) (𝓝 (S.recordAt n ω t (fun x => if M.mass x ≤ r t then f x else 0))) := by
  let g (s : ClockInterval H) := cutTest M (r s) f
  let h := fun x => if M.mass x ≤ r t then f x else 0
  have ht : Tendsto (fun s : ClockInterval H => (s : ℝ)) (𝓝[<] t) (𝓝 (t : ℝ)) :=
    continuous_subtype_val.continuousWithinAt.tendsto
  have hx (x) : Tendsto (fun s => g s x) (𝓝[<] t) (𝓝 (h x)) := by
    apply tendsto_const_nhds.congr'
    by_cases he : M.mass x ≤ r t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hh : M.mass x < r s := he.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hs))
      exact (ite_eq_left he : h x = f x).trans (ite_eq_left hh).symm
    · have hr : Tendsto (fun s : ClockInterval H => r s) (𝓝[<] t) (𝓝 (r t)) :=
        Real.continuous_exp.continuousAt.tendsto.comp ht.neg
      filter_upwards [hr.eventually_lt_const (lt_of_not_ge he)] with s hs
      exact (ite_eq_right he : h x = 0).trans (ite_eq_right hs.not_gt).symm
  simp only [recordAt_eq_horizonSum]
  exact tendsto_finsetSum _ fun k _ =>
    ((horizonWeight n H k).continuous.continuousWithinAt.tendsto.mul (hx _))

/-- The signed jump is the negative contribution of the full boundary shell.
The record includes the fractional weight at a crossing inside an event cell. -/
def movingCutJump (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) : ℝ :=
  -Real.sqrt (population n) * S.recordAt n ω t ({x | M.mass x = r t}.indicator f)

theorem tendsto_movingCutRecord_sub_jump (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    Tendsto (S.movingCutRecord n f ω) (𝓝[<] t)
      (𝓝 (S.movingCutRecord n f ω t - S.movingCutJump n f ω t)) := by
  have hc : Continuous (fun s : ClockInterval H => fluidLiveMean M s f) :=
    (continuous_fluidLiveMean_borel M hf hb).comp continuous_subtype_val
  have he : S.recordAt n ω t (fun x => if M.mass x ≤ r t then f x else 0) =
      S.recordAt n ω t (cutTest M (r t) f) +
      S.recordAt n ω t ({x | M.mass x = r t}.indicator f) := by
    simp only [recordAt_eq_horizonSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_add]
    generalize S.horizonPosition n H ω k = x
    rcases lt_trichotomy (M.mass x) (r t) with h | h | h
    · simp [cutTest,h,h.le,h.ne,Set.indicator]
    · simp [cutTest,h,Set.indicator]
    · simp [cutTest,h.not_ge,h.not_gt,h.ne',Set.indicator]
  have hl := ((S.tendsto_movingCut_recordAt_left n ω (f := f) t).sub
    hc.continuousWithinAt.tendsto).const_mul (Real.sqrt (population n))
  simp only [movingCutRecord, centeredRecord, fluidRecordMean_cutTest, movingCutJump]
  rw [he] at hl
  convert hl using 2
  · simp only [movingCutRecord, centeredRecord, fluidRecordMean_cutTest]
  ring

/-- The actual raw vector loses exactly this signed shell contribution
in each moving coordinate. The same crossing time is used for every label. -/
theorem tendsto_recordCutRawPath_sub_jump {a : ℕ} (F : Fin a → RecordCutTest d)
    (hH : 0 ≤ H) (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin a)
    (hi : (F i).moving = true) (t : ClockInterval H) :
    Tendsto (fun s => (S.recordCutRawPath F hH n ω).val s i) (𝓝[<] t)
      (𝓝 ((S.recordCutRawPath F hH n ω).val t i - S.movingCutJump n (F i).mark ω t)) := by
  simp only [recordCutRawPath_apply,recordCutValue,RecordCutTest.test,hi,ite_true]
  exact S.tendsto_movingCutRecord_sub_jump n (F i).measurable (F i).bounded.choose_spec ω t

theorem abs_movingCutJump_le (n : ℕ) {f : Point d → ℝ}
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    |S.movingCutJump n f ω t| ≤ B * (Real.sqrt (population n) *
      S.historicalAtomMaximum n ⌈population n * H⌉₊ ω) := by
  have hB := (abs_nonneg _).trans (hb 0)
  rw [movingCutJump, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (S.recordAt_shell_le_historicalAtomMaximum n ω t (r t)) hB)
  simp only [recordAt_eq_horizonSum,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  have hw : 0 ≤ horizonWeight n H k t := by
    cases k with
    | inl i => change 0 ≤ 1 / population n; unfold population; positivity
    | inr j =>
      change 0 ≤ cellPart n t j / population n
      exact div_nonneg (le_min zero_le_one (le_max_left _ _)) (by unfold population; positivity)
  rw [abs_mul, abs_of_nonneg hw, mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ hw
  by_cases he : M.mass (S.horizonPosition n H ω k) = r t
  · simpa [Set.indicator,he] using hb (S.horizonPosition n H ω k)
  · simp [Set.indicator,he]

/-- Maximum over all candidate clocks. Records below the terminal shell
contribute the zero clock, where the boundary mass always vanishes. -/
def movingCutJumpMax (hH : 0 ≤ H) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : HorizonRecord n H =>
    |S.movingCutJump n f ω (recordShellClock M hH (S.horizonPosition n H ω k))|

theorem movingCutJump_zero (hH : 0 ≤ H) (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) :
    S.movingCutJump n f ω (⟨0,le_rfl,hH⟩ : ClockInterval H) = 0 := by
  rw [movingCutJump,recordAt_eq_horizonSum]
  simp [Set.indicator,r,fun x => (M.mass_lt_one x).ne]

theorem movingCutJumpMax_isGreatest (hH : 0 ≤ H) (n : ℕ)
    (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    IsGreatest (range fun t : ClockInterval H => |S.movingCutJump n f ω t|)
      (S.movingCutJumpMax hH n f ω) := by
  let τ (k : HorizonRecord n H) := recordShellClock M hH (S.horizonPosition n H ω k)
  let g k := |S.movingCutJump n f ω (τ k)|
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  refine ⟨⟨τ k, hk.symm⟩, ?_⟩
  rintro _ ⟨t,rfl⟩
  by_cases he : ∃ i : HorizonRecord n H, M.mass (S.horizonPosition n H ω i) = r t
  · obtain ⟨i, hi⟩ := he
    have hge : r H ≤ r t := Real.exp_le_exp.mpr (neg_le_neg t.property.2)
    have ht : τ i = t := by
      unfold τ recordShellClock
      rw [hi, ite_eq_right hge.not_gt, r, Real.log_exp, neg_neg, projIcc_of_mem hH t.property]
    exact (congrArg (fun u : ClockInterval H => |S.movingCutJump n f ω u|) ht.symm).le.trans
      (Finset.le_sup' g (Finset.mem_univ i))
  · push Not at he
    have hz : S.movingCutJump n f ω t = 0 := by
      rw [movingCutJump,recordAt_eq_horizonSum]
      simp [Set.indicator,he]
    dsimp only
    rw [hz,abs_zero]
    exact (abs_nonneg _).trans_eq hk.symm

theorem measurable_movingCutJumpMax (hH : 0 ≤ H) (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) : Measurable (S.movingCutJumpMax hH n f) := by
  let τ (k : HorizonRecord n H) ω := recordShellClock M hH (S.horizonPosition n H ω k)
  let g k ω := |S.movingCutJump n f ω (τ k ω)|
  have hg (k) : Measurable (g k) := by
    have ht : Measurable (τ k) :=
      (measurable_recordShellClock M hH).comp (S.measurable_horizonPosition n k)
    have hr : Measurable (fun ω => r (τ k ω)) := Real.measurable_exp.comp ht.subtype_val.neg
    simp only [g,movingCutJump,recordAt_eq_horizonSum]
    refine continuous_abs.measurable.comp ?_
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    have hi := S.measurable_horizonPosition n (H := H) i
    exact ((horizonWeight n H i).continuous.measurable.comp ht).mul
      ((hf.comp hi).indicator (measurableSet_eq_fun (M.measurable_mass.comp hi) hr))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hg i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

variable (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hS hc hcC

theorem movingCutJumpMax_moment (hH : 0 ≤ H) (n p : ℕ) (hp : 0 < p)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let μ := runLaw M.toSamplerData n
    let A := fun ω => Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n * H⌉₊ ω
    MemLp (S.movingCutJumpMax hH n f) p μ ∧
      lpNorm (S.movingCutJumpMax hH n f) p μ ≤ B * lpNorm A p μ := by
  intro μ A
  obtain ⟨E, _⟩ := S.movingCut_inputs κ hc hcC hS hH
  have ha : MemLp A p μ := (S.lpNorm_scaled_historicalAtomMaximum_le_bins E n p hp hH).1
  have hd (ω) : ‖S.movingCutJumpMax hH n f ω‖ ≤ (B • A) ω := by
    obtain ⟨t, ht⟩ := (S.movingCutJumpMax_isGreatest hH n f ω).1
    rw [← ht, Real.norm_eq_abs, abs_abs]
    exact S.abs_movingCutJump_le n hb ω t
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨(ha.const_smul B).mono' (S.measurable_movingCutJumpMax hH n hf).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real (ha.const_smul B) hd).trans_eq ?_⟩
  rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hB]
  rfl

/-- The maximum jump vanishes on the actual row laws at every positive
integer order, in particular at all the even orders in G5.24. -/
theorem tendsto_lpNorm_movingCutJumpMax (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Tendsto (fun n => lpNorm (S.movingCutJumpMax hH n f) p (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  have h : AdaptiveBounds S (clippedFamily M hc hcC hH) H := by
    rcases hS with rfl | rfl
    · exact clippedBounds M hc hcC κ hH
    · exact oracleBounds M hc hcC κ hH
  exact squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => (S.movingCutJumpMax_moment κ hc hcC hS hH n p hp hf hb).2)
    (by simpa using (h.atom p hp).const_mul B)

end ParticleReview.AdaptiveRule
