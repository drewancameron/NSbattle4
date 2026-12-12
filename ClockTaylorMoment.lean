module

public import ClockTaylorBound
public import ClockTaylorEnvelope
public import CutoffClockControl
public import PositiveCutoffs

/-! # Unlocalized Taylor remainder for both physical cutoff clocks (G5.51) -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- On the original row law, one bound holds at every time, including
the initial maximum, all completed-event knots and the assigned endpoint. -/
theorem ae_sup_clockError_le (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ‖supError H (clockError M F h n) ω‖ ≤
      (1 / ((r H/2)^2 * sqrt (population n))) * (clockTaylorEnvelope M n H ω)^3 := by
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl, hH⟩⟩
  filter_upwards [positiveCutoffs M n] with ω hp
  unfold supError
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
  apply ciSup_le
  intro t
  have hpos := (hp (completed n H)).1
  have hlog := neg_log_cutoffAt_bounds M h n ω t.2 hpos
  have ht := scaled_clock_taylor_le t.2 (by unfold population; positivity : 0 < population n)
    (hpos.trans_le (cutoffAt_bounds M h n ω t.2).1) (hlog.1.trans hlog.2) hlog.2
    (scaled_cutoffAt_sub_r_le M h n ω t.2)
  rw [clockError_eq_cutoffAt]
  exact ht.trans_eq (by unfold clockTaylorEnvelope; ring)

/-- A common constant over all rows for each positive integer moment order
of the time-supremum remainder. No deterministic lower cutoff is imposed. -/
theorem clockTaylor_moment (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (supError H (clockError M F h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (clockError M F h n)) p (runLaw M.toSamplerData n) ≤
        C / sqrt (population n) := by
  obtain ⟨C,hC,hb⟩ := clockTaylorEnvelope_cube_moment M hH p hp
  have hr : 0 < r H/2 := half_pos (exp_pos _)
  refine ⟨C/(r H/2)^2,by positivity,?_⟩
  intro n
  let D := 1/((r H/2)^2 * sqrt (population n))
  have hN : 0 < population n := by unfold population; positivity
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hmain := ae_sup_clockError_le M F hH h n
  have henv := (hb n).1.const_smul D
  have hm := (measurable_sup_clockError M F h n hH).aestronglyMeasurable (μ := runLaw M.toSamplerData n)
  have hs : MemLp (supError H (clockError M F h n)) p (runLaw M.toSamplerData n) :=
    henv.mono' hm hmain
  refine ⟨hs,?_⟩
  calc
    _ ≤ lpNorm (D • (fun ω => (clockTaylorEnvelope M n H ω)^3)) p (runLaw M.toSamplerData n) :=
      ENNReal.toReal_mono henv.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hmain)
    _ = D * lpNorm (fun ω => (clockTaylorEnvelope M n H ω)^3) p (runLaw M.toSamplerData n) := by
      rw [lpNorm_const_smul,Real.nnnorm_of_nonneg hd]
      rfl
    _ ≤ D*C := mul_le_mul_of_nonneg_left (hb n).2 hd
    _ = _ := by unfold D; ring

/-- The Taylor field of the challenge, with its integral and real-root
conventions and with the bound valid from the first row. -/
theorem taylor_companion_of_model (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) (k : ℕ) (hk : 0 < k) :
    (∀ n, Integrable (fun ω => supError H (clockError M F h n) ω ^ (2*k))
      (runLaw M.toSamplerData n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      errorNorm (runLaw M.toSamplerData n) H (2*k) (clockError M F h n) ≤ C / sqrt (population n) := by
  let p := 2*k
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨C,hC,hb⟩ := clockTaylor_moment M F hH h p hp
  have he (n ω) : ‖supError H (clockError M F h n) ω‖ = supError H (clockError M F h n) ω :=
    Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)
  refine ⟨fun n => ?_, C, hC, Eventually.of_forall fun n => ?_⟩
  · simpa only [he,p] using (hb n).1.integrable_norm_pow hp.ne'
  · have hh := (hb n).2
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) (hb n).1.aestronglyMeasurable] at hh
    change errorNorm (runLaw M.toSamplerData n) H p (clockError M F h n) ≤ _
    simpa only [errorNorm,ENNReal.toReal_natCast,Real.rpow_natCast,he] using hh

end NestedSampling
