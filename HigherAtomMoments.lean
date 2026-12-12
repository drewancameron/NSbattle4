module

public import CopyAtomMoments
public import HistoricalHigherMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Higher moments of the largest historical mass-level atom (G4.19) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- G4.19 for each positive integer order. Integrate the multiplicity tail
on the same row as the simultaneous physical mass-level identity. -/
theorem lpNorm_scaled_historicalAtomMaximum_le_order (M : Model d) (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    let N := population n
    let J := ⌈N*H⌉₊
    let A := fun ω => sqrt N * historicalAtomMaximum M n J ω
    MemLp A p (runLaw M.toSamplerData n) ∧
    lpNorm A p (runLaw M.toSamplerData n) ≤
      (log (2*(N+J))+p)/(copyExponent (2*H+1)*sqrt N) := by
  intro N J A
  let D := M.toSamplerData
  let μ := runLaw D n
  let rate := copyExponent (2*H+1)
  let K := 2*(N+J)
  let h := log K
  let Y (ω : Noise D n) := rate * maximumAccumulatedCopies D n J ω
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs := sqrt_pos.mpr hN
  have hrate : 0 < rate := copyExponent_pos (by positivity)
  have hK : 1 ≤ K := by
    dsimp [K,N,population]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) J]
  have hh : 0 ≤ h := log_nonneg hK
  have hYm : Measurable Y := (measurable_maximumAccumulatedCopies D n J).const_mul _
  have hYn (ω) : 0 ≤ Y ω := by
    apply mul_nonneg hrate.le
    rw [maximumAccumulatedCopies, Finset.le_sup'_iff]
    exact ⟨.inl 0, Finset.mem_univ _, (accumulatedCopies_bounds ..).1⟩
  have ht (u : ℝ) (_hu : 0 < u) : μ.real {ω | h+1*u < Y ω} ≤ exp (-u) := by
    let y := (u+h)/rate
    have hsub : {ω | h+1*u < Y ω} ⊆
        {ω | ∃ z ∈ recordedSites D n ω J, y ≤ accumulatedCopies D n J ω z} := by
      intro ω hω
      have hy : y ≤ maximumAccumulatedCopies D n J ω := by
        apply (div_le_iff₀ hrate).mpr
        change h+1*u < rate * maximumAccumulatedCopies D n J ω at hω
        linarith
      rw [maximumAccumulatedCopies, Finset.le_sup'_iff] at hy
      obtain ⟨i, _, hi⟩ := hy
      refine ⟨recordedPosition D n J ω i, ?_, hi⟩
      cases i with
      | inl i => exact Or.inl ⟨i,rfl⟩
      | inr j => exact Or.inr ⟨j,j.2,rfl⟩
    refine (measureReal_mono hsub).trans ((max_accumulatedCopies_tail_horizon M n hH y).trans_eq ?_)
    change K * exp (-rate*y) = exp (-u)
    rw [show -rate*y = -u-h by dsimp [y]; field_simp; ring,
      Real.exp_sub, Real.exp_log (zero_lt_one.trans_le hK)]
    field_simp
  obtain ⟨hYL,hYp⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hYm hYn hh zero_le_one ht
  rw [one_mul] at hYp
  let c := (rate*sqrt N)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hA : A =ᵐ[μ] c • Y := by
    filter_upwards [historicalAtomMaximum_eq_maximumAccumulatedCopies M n] with ω he
    change sqrt N * historicalAtomMaximum M n J ω = (rate*sqrt N)⁻¹ * (rate*maximumAccumulatedCopies D n J ω)
    rw [he]
    change sqrt N * (_ / N) = _
    field_simp [hN.ne',hs.ne',hrate.ne']
    rw [Real.sq_sqrt hN.le]
  refine ⟨(hYL.const_smul c).ae_eq hA.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hA, toReal_eLpNorm, lpNorm_const_smul]
  simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hYp hc).trans_eq (by dsimp [c,h,K,rate]; ring)

theorem lpNorm_scaled_historicalAtomMaximum_le_log_order (M : Model d) (n p : ℕ) (hp : 0 < p) {H : ℝ}
    (hH : 0 ≤ H) :
    let N := population n
    lpNorm (fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω) p (runLaw M.toSamplerData n) ≤
      (log N / sqrt N + (log (2*H+3)+p)/sqrt N) / copyExponent (2*H+1) := by
  intro N
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hN₂ : 2 ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK : 0 < 2*H+3 := by positivity
  have hc := Nat.ceil_lt_add_one (mul_nonneg hN.le hH)
  have hlog := Real.log_le_log (by positivity : 0 < 2*(N+⌈N*H⌉₊)) (y := N*(2*H+3)) (by linarith)
  rw [Real.log_mul hN.ne' hK.ne'] at hlog
  have hu := copyExponent_pos (by positivity : 0 < 2*H+1).le
  have hs := sqrt_pos.mpr hN
  refine (lpNorm_scaled_historicalAtomMaximum_le_order M n p hp hH).2.trans ?_
  change (log (2*(N+⌈N*H⌉₊)) + p)/_ ≤ _
  apply (div_le_div_of_nonneg_right (add_le_add hlog (le_refl (p:ℝ))) (mul_nonneg hu.le hs.le)).trans_eq
  ring

/-- The explicit row-uniform G4.19 constant, including the initial-only horizon. -/
theorem lpNorm_scaled_historicalAtomMaximum_uniform_order (M : Model d) (n p : ℕ) (hp : 0 < p) {H : ℝ}
    (hH : 0 ≤ H) :
    let N := population n
    lpNorm (fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω) p (runLaw M.toSamplerData n) ≤
      ((log (2*H+3)+p)/sqrt 2 + 2/exp 1) / copyExponent (2*H+1) := by
  intro N
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hN₂ : 2 ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := sqrt_pos.mpr hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [Real.log_div hs.ne' (exp_pos 1).ne', Real.log_exp, Real.log_sqrt hN.le] at hlog
  have hb : log N/sqrt N ≤ 2/exp 1 := (div_le_iff₀ hs).mpr (by rw [show 2/exp 1 * sqrt N = 2*(sqrt N / exp 1) by ring]; linarith only [hlog])
  have hn : 0 ≤ log (2*H+3) + p := add_nonneg (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  have hv := div_le_div_of_nonneg_left hn (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) (sqrt_le_sqrt hN₂)
  refine (lpNorm_scaled_historicalAtomMaximum_le_log_order M n p hp hH).trans ?_
  apply div_le_div_of_nonneg_right _ (copyExponent_pos (by positivity)).le
  linarith only [hb,hv]

/-- The √N-scaled largest historical atom vanishes in Lᵖ on the actual row laws. -/
theorem tendsto_lpNorm_scaled_historicalAtomMaximum_order (M : Model d) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω => sqrt (population n) *
      historicalAtomMaximum M n ⌈population n*H⌉₊ ω) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => log (population n)/sqrt (population n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => (log (2*H+3)+p)/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hlog.add hc).div_const (copyExponent (2*H+1))) (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_scaled_historicalAtomMaximum_le_log_order M n p hp hH)

end NestedSampling
