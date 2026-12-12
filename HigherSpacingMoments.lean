module

public import InitialSpacingBounds
public import HistoricalHigherMoments
public import CutoffFluctuationMoment
public import EvidenceProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Higher initial spacing moments and the current/revealed cutoff offset (G4.24) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- The largest empty interval with the two endpoints adjoined, at every
positive integer order under the original row law. -/
theorem initialSpacing_moment_order (M : Model d) (n p : ℕ) (hp : 0 < p) :
    MemLp (initialSpacing M n) p (runLaw M.toSamplerData n) ∧
    lpNorm (initialSpacing M n) p (runLaw M.toSamplerData n) ≤
      (log (population n + 1) + p) / population n := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hlog : 0 ≤ log (N+1) := log_nonneg (by linarith)
  have hpos (ω) : 0 ≤ initialSpacing M n ω := by
    have h := revealed_sub_current_le_initialSpacing M n ω 0
    exact h.1.trans h.2
  have ht (u : ℝ) (hu : 0 < u) :
      (runLaw M.toSamplerData n).real {ω | log (N+1)/N + (1/N)*u < initialSpacing M n ω}
        ≤ exp (-u) := by
    let a := log (N+1)/N + (1/N)*u
    by_cases ha : a ≤ 1
    · refine (initialSpacing_tail M n (a := a) ⟨by dsimp [a]; positivity,ha⟩).trans ?_
      have he : 1-a ≤ exp (-a) := by linarith [Real.add_one_le_exp (-a)]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr ha) he (n+2))
        (show 0 ≤ N+1 by positivity)).trans_eq
      rw [← Real.exp_nat_mul, show ((n+2 : ℕ) : ℝ) = N by simp [N,population],
        show N * -a = -u-log (N+1) by dsimp [a]; field_simp; ring,
        Real.exp_sub, Real.exp_log (by positivity)]
      field_simp
    · have hle (ω) : initialSpacing M n ω ≤ 1 := by
        refine csSup_le ⟨0, 0, 0, le_rfl, zero_le_one, le_rfl, by simp, by simp⟩ ?_
        rintro _ ⟨x,y,hx,hy,_,_,rfl⟩
        exact (sub_le_self _ hx).trans hy
      have he : {ω | a < initialSpacing M n ω} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => ha (le_trans (le_of_lt hω) (hle ω))
      change (runLaw M.toSamplerData n).real {ω | a < initialSpacing M n ω} ≤ _
      rw [he, measureReal_empty]
      exact exp_nonneg _
  obtain ⟨hm,hb⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp (measurable_initialSpacing M n)
    hpos (div_nonneg hlog hN.le) (by positivity : 0 ≤ 1/N) ht
  exact ⟨hm,hb.trans_eq (by dsimp [N]; ring)⟩

/-- Both cutoffs are step processes indexed by the number of completed
events. At zero the current value is the original maximum and the revealed
value is exactly one. -/
def scaledCutoffOffsetSup (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  sqrt (population n) * ⨆ t : ClockInterval H,
    |currentMass M n ω (completed n t) - revealedMass M n ω (completed n t)|

theorem scaledCutoffOffsetSup_eq_grid (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    scaledCutoffOffsetSup M n H ω = sqrt (population n) *
      ⨆ j : Fin (completed n H + 1), |currentMass M n ω j - revealedMass M n ω j| := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let f (j : ℕ) := |currentMass M n ω j - revealedMass M n ω j|
  have he : range (fun t : ClockInterval H => f (completed n t)) =
      range (fun j : Fin (completed n H + 1) => f j) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨⟨_,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      have hj : (j.val:ℝ) ≤ N * H :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)).trans (Nat.floor_le (mul_nonneg hN.le hH))
      refine ⟨⟨(j.val:ℝ)/N, by positivity, (div_le_iff₀ hN).mpr (by rwa [mul_comm])⟩, ?_⟩
      exact congrArg f (completed_grid n j)
  exact congrArg (fun s : Set ℝ => sqrt N * sSup s) he

theorem measurable_scaledCutoffOffsetSup (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (scaledCutoffOffsetSup M n H) := by
  have hr (j : ℕ) : Measurable (fun ω => revealedMass M n ω j) := by
    cases j with
    | zero => exact measurable_const
    | succ j =>
      simp_rw [ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt]
      exact measurable_currentMass M n j
  simp_rw [show scaledCutoffOffsetSup M n H = _ from funext (scaledCutoffOffsetSup_eq_grid M n hH),
    ← Real.norm_eq_abs]
  exact (Measurable.iSup fun j : Fin (completed n H + 1) => ((measurable_currentMass M n j).sub (hr j)).norm).const_mul _

/-- A quantitative comparison on the actual law, also valid for H = 0. -/
theorem scaledCutoffOffsetSup_moment_order (M : Model d) (n p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    MemLp (scaledCutoffOffsetSup M n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (scaledCutoffOffsetSup M n H) p (runLaw M.toSamplerData n) ≤
      (log (population n + 1) + p) / sqrt (population n) := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs := sqrt_pos.mpr hN
  obtain ⟨hm,hb⟩ := initialSpacing_moment_order M n p hp
  have hu := hm.const_smul (sqrt N)
  have hdom (ω) : ‖scaledCutoffOffsetSup M n H ω‖ ≤ (sqrt N • initialSpacing M n) ω := by
    rw [scaledCutoffOffsetSup_eq_grid M n hH,Real.norm_of_nonneg (mul_nonneg hs.le
      (Real.iSup_nonneg fun _ => abs_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hs.le
    apply ciSup_le
    intro j
    have h := revealed_sub_current_le_initialSpacing M n ω j
    rw [abs_sub_comm,abs_of_nonneg h.1]
    exact h.2
  refine ⟨hu.mono' (measurable_scaledCutoffOffsetSup M n hH).aestronglyMeasurable
    (ae_of_all _ hdom), (lpNorm_mono_real hu hdom).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hs.le]
  apply (mul_le_mul_of_nonneg_left hb hs.le).trans_eq
  change sqrt N * ((log (N+1)+p)/N) = (log (N+1)+p)/sqrt N
  field_simp
  rw [sq_sqrt hN.le]

/-- G4.24 for every positive integer order, with the same full-horizon
maximum of the two physical step cutoffs. -/
theorem tendsto_lpNorm_scaledCutoffOffsetSup (M : Model d) (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (scaledCutoffOffsetSup M n H) p (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => log (population n)/sqrt (population n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => (log 2+p)/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hlog.add hc) (fun _ => lpNorm_nonneg) ?_
  intro n
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos := zero_lt_one.trans_le hn
  have h := Real.log_le_log (by positivity : 0 < population n + 1)
    (show population n + 1 ≤ population n * 2 by linarith)
  rw [Real.log_mul hpos.ne' (by norm_num)] at h
  refine (scaledCutoffOffsetSup_moment_order M n p hp hH).2.trans ?_
  dsimp only
  rw [← add_div,← add_assoc]
  exact div_le_div_of_nonneg_right (add_le_add_left h _) (sqrt_nonneg _)

end NestedSampling
