module

public import ParticlePlateauPayoffReport
public import ParticlePlateauPayoffGap

/-! # Covariance of completed totals at two strict bin cuts

A row L² comparison transfers the mixed second moment from the two
product survival reports. The times need not be distinct or ordered. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Plateau
variable {d : ℕ}

theorem cutReport_target (M : Model d) {H b : ℝ} (hH : 0 ≤ H) (hb : 0 ≤ b) :
    target M (cutReport M hH b) = r b := by
  change (∫ x, {y | M.mass y < r b}.indicator (1 : Point d → ℝ) x ∂M.prior) = r b
  rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const)]
  exact prior_mass_cut M ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)⟩

variable {M : Model d} (S : RefreshSchedule M) {H b c : ℝ}

theorem cutReport_value (hH : 0 ≤ H) (hb : 0 ≤ b) (n : ℕ) (ω : Noise M.toSamplerData n) :
    reportValue S (cutReport M hH b) n ω = Real.sqrt (population n) *
      (totalAt S H (cutTest M (r b) (fun _ => 1)) n ω - r b) := by
  rw [reportValue_eq, cutReport_target M hH hb]
  rfl

private def productReport (d : ℕ) (hb : b ∈ Ico 0 H) : Report d H :=
  Report.threshold b hb (fun _ => 1) measurable_const ⟨1,fun _ => abs_one.le⟩ 1

private theorem cut_product_gap (hrev : S.Reversible) (hH : 0 ≤ H) (hb : b ∈ Ico 0 H) :
    RowL2 M (fun n ω => reportValue S (cutReport M hH b) n ω -
      reportValue S (productReport d hb) n ω) := by
  apply (cut_survival_gap S hrev hb).congr
  intro n ω
  rw [cutReport_value S hH hb.1]
  change _ = _ - Real.sqrt (population n) * (survival S H b n ω - r b)
  ring

private theorem report_norm_limit (hrev : S.Reversible) (q : Report d H) :
    Tendsto (fun n => lpNorm (reportValue S q n) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 (Real.sqrt (reportEntry S q q))) := by
  apply (reportValue_second_moment S hrev q q).sqrt.congr
  intro n
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
    (reportValue_memLp_two S hrev q n).aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, ← one_div, Real.norm_eq_abs, ← sq]

/-- In both slots use the clocks from a common run. Their covariance
includes the initial sample and can be singular. -/
theorem cutReport_cov (hrev : S.Reversible) (hH : 0 ≤ H) (hb : b ∈ Ico 0 H) (hc : c ∈ Ico 0 H) :
    reportEntry S (cutReport M hH b) (cutReport M hH c) = survivalCov S b c := by
  let q := productReport d hb
  let z := productReport d hc
  have he : reportEntry S q z = survivalCov S b c :=
    tendsto_nhds_unique (statistic_covariance S hrev q z) (survival_covariance S hrev hb hc)
  rw [← he]
  apply tendsto_nhds_unique (reportValue_second_moment S hrev (cutReport M hH b) (cutReport M hH c))
  exact (cut_product_gap S hrev hH hb).mixed (cut_product_gap S hrev hH hc)
    (reportValue_memLp_two S hrev q) (reportValue_memLp_two S hrev z)
    (report_norm_limit S hrev q) (report_norm_limit S hrev z)
    (reportValue_second_moment S hrev q z)

end ParticleReview.Plateau
