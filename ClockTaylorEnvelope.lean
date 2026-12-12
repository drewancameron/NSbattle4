module

public import ClockLogTails
public import HigherCutoffMoments

/-! # A common polynomial envelope for the two log-clock remainders (G5.47–51) -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling
variable {d : ℕ} {H : ℝ}

/-- The terminal log and the scaled current cutoff control the Taylor
remainder on the entire observation interval, including the initial event. -/
def clockTaylorEnvelope (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  1 + (-Real.log (currentMass M n ω (completed n H))) + (scaledCurrentCutoffSup M n H ω + 2)

theorem clockTaylorEnvelope_nonneg (M : Model d) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ clockTaylorEnvelope M n H ω := by
  obtain ⟨h₀,h₁⟩ := currentMass_bounds M n ω (completed n H)
  have hy := neg_nonneg.mpr (Real.log_nonpos h₀ h₁)
  have hc : 0 ≤ scaledCurrentCutoffSup M n H ω :=
    Real.iSup_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  unfold clockTaylorEnvelope
  positivity

private theorem lpNorm_pow_eq_integral_norm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ) :
    lpNorm f p μ ^ p = ∫ ω, ‖f ω‖ ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hf,
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'

private theorem cube_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 0 < p) {B : ℝ}
    (hf : MemLp f (↑(3*p : ℕ)) μ) (hb : lpNorm f (↑(3*p : ℕ)) μ ≤ B) :
    MemLp (fun ω => f ω ^ 3) p μ ∧ lpNorm (fun ω => f ω ^ 3) p μ ≤ B ^ 3 := by
  have hm : AEStronglyMeasurable (fun ω => f ω ^ 3) μ := hf.aestronglyMeasurable.pow 3
  have hp' : 0 < 3*p := by positivity
  refine ⟨(integrable_norm_rpow_iff hm (by positivity) (by simp)).mp ?_, ?_⟩
  · simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,norm_pow,← pow_mul] using
      hf.integrable_norm_pow hp'.ne'
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (pow_nonneg (lpNorm_nonneg.trans hb) _) hp.ne').mp
  rw [lpNorm_pow_eq_integral_norm_pow hp hm, ← pow_mul]
  simp only [norm_pow,← pow_mul]
  rw [← lpNorm_pow_eq_integral_norm_pow hp' hf.aestronglyMeasurable]
  exact pow_le_pow_left₀ lpNorm_nonneg hb _

/-- G5.51 uses a single envelope on all runs. Its cube has bounded Lᵖ
norm by G5.47 and the current cutoff estimate at order 3p. -/
theorem clockTaylorEnvelope_cube_moment (M : Model d) (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (fun ω => (clockTaylorEnvelope M n H ω)^3) p (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => (clockTaylorEnvelope M n H ω)^3) p (runLaw M.toSamplerData n) ≤ C := by
  let q := 3*p
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : 1 ≤ (q : ENNReal) := by exact_mod_cast hq
  obtain ⟨B,hB,hb⟩ := scaledCurrentCutoff_moments_order M q hq hH
  refine ⟨(1 + ((2:ℝ)^M.T * (2*H+1) + q) + (B + 2))^3, by positivity, fun n => ?_⟩
  obtain ⟨hm,hy⟩ := currentClock_terminal_moment_order M n q hq hH
  obtain ⟨hc,ht,_⟩ := hb n
  have h₁ : MemLp (fun _ => (1:ℝ)) q (runLaw M.toSamplerData n) := memLp_const _
  have h₂ : MemLp (fun _ => (2:ℝ)) q (runLaw M.toSamplerData n) := memLp_const _
  apply cube_moment hp ((h₁.add hm).add (hc.add h₂))
  apply (lpNorm_add_le (h₁.add hm) hq').trans
  apply add_le_add
  · apply (lpNorm_add_le h₁ hq').trans
    exact add_le_add (by simp [hq.ne']) hy
  · apply (lpNorm_add_le hc hq').trans
    exact add_le_add ht (by simp [hq.ne'])

end NestedSampling
