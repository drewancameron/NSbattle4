module

public import ParticleAdaptiveCurrentMass
public import ParticleAdaptivePhysicalSup
public import ParticleAdaptiveTaylor
public import ParticleFamilyTransfer

/-! # Physical mass and log-clock comparisons on the original adaptive rows

For each cutoff convention, the errors in G5.44 and G5.51 are controlled
uniformly in time before taking the row norm. Each comparison uses only
the observations of the selected rule on its own cloud. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {H c C : ℝ}

section
variable {X : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ}

private theorem uniform_of_bound (hH : 0 ≤ H)
    (hm : ∀ n, Measurable (supError H (X n)))
    {B : (n : ℕ) → Noise M.toSamplerData n → ℝ} (hb : RowL2 M B)
    (hd : ∀ n ω, ∀ t ∈ Icc 0 H, |X n ω t| ≤ B n ω) : UniformRowL2 M H X := by
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl, hH⟩⟩
  refine ⟨fun n ω => ⟨_, forall_mem_range.mpr fun t => hd n ω t t.2⟩,
    hb.of_dom (fun n => (hm n).aestronglyMeasurable) ?_⟩
  intro n ω
  rw [supError, abs_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
  exact ciSup_le fun t => hd n ω t t.2

/-- Evaluation on any deterministic sequence of times, without any continuity
assumption on that sequence. -/
theorem UniformRowL2.eval (h : UniformRowL2 M H X) (t : ℕ → ClockInterval H)
    (hm : ∀ n, Measurable fun ω => X n ω (t n)) :
    RowL2 M (fun n ω => X n ω (t n)) :=
  h.2.of_dom (fun n => (hm n).aestronglyMeasurable)
    (fun n ω => le_ciSup (h.1 n ω) (t n))

/-- Recover the integral and real-root conventions of the challenge. -/
theorem UniformRowL2.vanishesInL2 (h : UniformRowL2 M H X) : VanishesInL2 M H X := by
  obtain ⟨hi,hl⟩ := h.2.integral_sq
  exact ⟨hi,by simpa [errorNorm] using
    hl.rpow_const (p := ((2:ℝ)⁻¹)) (Or.inr (by norm_num))⟩

end

namespace AdaptiveRule
variable (S : AdaptiveRule M)
section
variable {P : Type} {W : WalkFamily M P} (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- G5.21 and G5.44. The revealed value lags one deletion. The largest initial spacing bounds the addition
to the current error, including the gap to one at zero. -/
theorem massComparison_of_selects (hH : 0 ≤ H) (h : CutoffKind) :
    UniformRowL2 M H (S.massResidual h) := by
  have hcur : RowL2 M (fun n => S.currentMassEnvelope n H) :=
    S.currentMassEnvelope_moments_of_selects E hsel hH
  have hx : RowL2 M (fun n => S.scaledCutoffOffsetSup n H) := by
    refine ⟨fun n => ?_, ?_⟩
    · simpa only [Nat.cast_ofNat] using (S.scaledCutoffOffsetSup_moment_order n 2 (by decide) hH).1
    · simpa only [Nat.cast_ofNat] using S.tendsto_lpNorm_scaledCutoffOffsetSup 2 (by decide) hH
  refine uniform_of_bound hH (fun n => (S.massResidual_sup h n hH).1) (hcur.add hx) ?_
  intro n ω t ht
  have ha : |S.massResidual .current n ω t| ≤ S.currentMassEnvelope n H ω :=
    S.currentMass_error_le n ω ht
  cases h with
  | current => exact ha.trans (le_add_of_nonneg_right (S.scaledCutoffOffsetSup_nonneg n H ω))
  | revealed =>
    rw [show S.massResidual .revealed n ω t = S.massResidual .current n ω t +
        sqrt (population n) * (S.revealedMass n ω (completed n t) - S.currentMass n ω (completed n t))
        by simp only [massResidual,scaledMass,cutoffAt]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact add_le_add ha (S.scaledCutoffOffset_le_sup n ω ht)

/-- G5.51 in every positive integer order. One constant works for both
conventions, on every row, with no truncation of the logarithm. -/
theorem logTaylor_moment_of_selects (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : CutoffKind) n,
      MemLp (supError H (S.logTaylorError h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (S.logTaylorError h n)) p (runLaw M.toSamplerData n) ≤
        B / sqrt (population n) := by
  obtain ⟨B,hB,hb⟩ := S.clockTaylorBound_moment _ E hsel hH p hp
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  refine ⟨B,hB,fun h n => ?_⟩
  have hm := (S.logTaylorError_sup h n hH).1.aestronglyMeasurable (μ := runLaw M.toSamplerData n)
  have hd : ∀ᵐ ω ∂runLaw M.toSamplerData n,
      ‖supError H (S.logTaylorError h n) ω‖ ≤ S.clockTaylorBound n H ω := by
    filter_upwards [S.ae_clockTaylor_le E hH n] with ω hω
    rw [supError,Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    exact ciSup_le fun t : ClockInterval H =>
      hω t t.2 (S.cutoffAt h n ω t) (by cases h <;> simp [cutoffAt])
  exact ⟨(hb n).1.mono' hm hd,
    (ENNReal.toReal_mono (hb n).1.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hd)).trans (hb n).2⟩

/-- The comparison is on the actual clocks of the selected rule, including
the terminal value when the last cell is partial. -/
theorem logClockComparison_of_selects (hH : 0 ≤ H) (h : CutoffKind) :
    UniformRowL2 M H (S.clockResidual h) := by
  obtain ⟨B,_,hb⟩ := S.logTaylor_moment_of_selects E hsel hH 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hb
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht : RowL2 M (fun n => supError H (S.logTaylorError h n)) :=
    ⟨fun n => (hb h n).1, squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hb h n).2)
      ((tendsto_sqrt_atTop.comp hN).const_div_atTop B)⟩
  have ha := (S.massComparison_of_selects E hsel hH h).2
  refine uniform_of_bound hH (fun n => (S.clockResidual_sup h n hH).1)
    (ht.add (ha.const_mul (exp H))) ?_
  intro n ω t hs
  rw [S.clockResidual_eq]
  apply (abs_sub ..).trans
  refine add_le_add ((S.logTaylorError_sup h n hH).2 ω t hs) ?_
  rw [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr hs.2) ((S.massResidual_sup h n hH).2 ω t hs)
    (abs_nonneg _) (exp_pos _).le

end

variable (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hc hcC hS

/-- G5.21 and G5.44. The revealed value lags one deletion. The largest initial spacing bounds the addition
to the current error, including the gap to one at zero. -/
theorem massComparison (hH : 0 ≤ H) (h : CutoffKind) :
    UniformRowL2 M H (S.massResidual h) := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  exact S.massComparison_of_selects E hsel hH h

/-- G5.51 in every positive integer order. One constant works for both
conventions, on every row, with no truncation of the logarithm. -/
theorem logTaylor_moment (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : CutoffKind) n,
      MemLp (supError H (S.logTaylorError h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (S.logTaylorError h n)) p (runLaw M.toSamplerData n) ≤
        B / sqrt (population n) := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  exact S.logTaylor_moment_of_selects E hsel hH p hp

/-- The comparison is on the actual clocks of the selected rule, including
the terminal value when the last cell is partial. -/
theorem logClockComparison (hH : 0 ≤ H) (h : CutoffKind) :
    UniformRowL2 M H (S.clockResidual h) := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  exact S.logClockComparison_of_selects E hsel hH h

/-- The two comparisons in the challenge notation. The same strict unit
cut supplies the leading term for all four physical coordinates. -/
theorem physicalMassAndClock (hH : 0 ≤ H) (h : CutoffKind) :
    VanishesInL2 M H (fun n ω t => sqrt (population n) * (S.cutoffAt h n ω t - r t) +
      r t * S.unitCutValue n ω t) ∧
    VanishesInL2 M H (fun n ω t => sqrt (population n) * (-log (S.cutoffAt h n ω t) - t) -
      S.unitCutValue n ω t) :=
  ⟨(S.massComparison κ hc hcC hS hH h).vanishesInL2,
    (S.logClockComparison κ hc hcC hS hH h).vanishesInL2⟩

end AdaptiveRule
end ParticleReview
