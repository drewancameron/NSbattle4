module

public import ParticleHorizonRecord
public import ParticleHorizonRangeRate

/-! # Consistency of interpolated records with growing horizons

Each population may use its own deterministic bounded Borel test.
The supremum includes every partial event in the interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- Convert a root-population estimate into a bound on the physical path. -/
theorem unscale_horizon {n p : ℕ} {H A : ℝ} (X : Noise M.toSamplerData n → ℝ → ℝ)
    (hz : let Z := supError H (fun ω t => sqrt (population n) * X ω t)
          MemLp Z p (runLaw M.toSamplerData n) ∧
            lpNorm Z p (runLaw M.toSamplerData n) ≤ A) :
    MemLp (supError H X) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H X) p (runLaw M.toSamplerData n) ≤ A / sqrt (population n) := by
  let q := sqrt (population n)
  have hq : 0 < q := by unfold q population; positivity
  let Z := supError H (fun ω t => q * X ω t)
  have he : Z = q • supError H X := by
    funext ω
    simp only [Z,supError,abs_mul,abs_of_pos hq,Pi.smul_apply,smul_eq_mul,
      Real.mul_iSup_of_nonneg hq.le]
  have hy : supError H X = q⁻¹ • Z := by rw [he,inv_smul_smul₀ hq.ne']
  rw [hy,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr hq.le),div_eq_inv_mul]
  exact ⟨hz.1.const_smul _, mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr hq.le)⟩

variable (S : RefreshSchedule M) {B : ℝ} {f : ℕ → Point d → ℝ} {H : ℕ → ℝ}

theorem record_horizon_lp (hrev : S.Reversible) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, |f n x| ≤ B) (p : ℕ) (hp : 0 < p) (hH : ∀ n, 0 ≤ H n)
    (hr : Tendsto (fun n => exp (recordExponent M * H n) / sqrt (population n)) atTop (𝓝 0)) :
    let Y n := supError (H n) (fun ω t =>
      S.recordAt n ω t (f n) - fluidRecordMean M t (f n))
    (∀ n, MemLp (Y n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Y n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := horizon_record S hrev p hp
  have hl n := unscale_horizon (M := M) (n := n) (H := H n) (p := p)
    (fun ω t => S.recordAt n ω t (f n) - fluidRecordMean M t (f n))
    (ha (hH n) n (hf n) (bf n))
  refine ⟨fun n => (hl n).1, squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hl n).2) ?_⟩
  have hu := hr.const_mul (A*B)
  rw [mul_zero] at hu
  exact hu.congr fun n => by ring

theorem record_log_lp (hrev : S.Reversible) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, |f n x| ≤ B) (p : ℕ) (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (hsmall : c < 1 / (2 * recordExponent M)) :
    let Y n := supError (c * log (population n)) (fun ω t =>
      S.recordAt n ω t (f n) - fluidRecordMean M t (f n))
    (∀ n, MemLp (Y n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Y n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  apply record_horizon_lp S hrev hf bf p hp
  · intro n
    exact mul_nonneg hc (log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]))
  · exact exp_horizon_log (recordExponent_pos M) hsmall (Eventually.of_forall fun _ => le_rfl)

end ParticleReview.Shrinking
