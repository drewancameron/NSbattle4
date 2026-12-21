module

public import ParticleCovariance
public import ParticleExcess

/-! # Actual clearance and survival covariances under the row laws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {b c H : ℝ}

def survival (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (1 - 1 / population n) ^ hit S H b n ω

private def unitReport (d : ℕ) (hb : b ∈ Ico 0 H) (i : Fin 4) : Report d H :=
  Report.threshold b hb (fun _ => 1) measurable_const ⟨1,fun _ => by norm_num⟩ i

/-- In particular the variance targeted by the family fit is the limiting
scaled variance of the actual capped clearance time. -/
theorem hitTime_covariance (hrev : S.Reversible) (hb : b ∈ Ico 0 H) (hc : c ∈ Ico 0 H) :
    Tendsto (fun n => population n * covariance (hitTime S H b n) (hitTime S H c n)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (refreshXiCov M S.moves b (cutTest M (r b) (fun _ => 1))
        c (cutTest M (r c) (fun _ => 1)))) := by
  let Q : Fin 2 → Report d H := ![unitReport d hb 0,unitReport d hc 0]
  have he := reportCov_time_time S hrev Q 0 1 rfl rfl
  have hl : Tendsto _ _ (𝓝 (reportCov S Q 0 1)) := statistic_covariance S hrev (Q 0) (Q 1)
  rw [he] at hl
  exact hl

/-- The signed correction to the Poisson covariance for the finite-attempt
sampler, with no assumption on the sign of either product. -/
theorem hitTime_covariance_split (hrev : S.Reversible) (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c < H) :
    let U s := refreshBackward M S.moves s b (cutTest M (r b) (fun _ => 1))
    let V s := refreshBackward M S.moves s c (cutTest M (r c) (fun _ => 1))
    Tendsto (fun n => population n * covariance (hitTime S H b n) (hitTime S H c n)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (b + ∫ s in Ioo 0 b, splitCov S s (U s) (V s))) := by
  intro U V
  rw [← clock_covariance_split S hrev hb hbc]
  exact hitTime_covariance S hrev ⟨hb,hbc.trans_lt hc⟩ ⟨hb.trans hbc,hc⟩

theorem survival_covariance (hrev : S.Reversible) (hb : b ∈ Ico 0 H) (hc : c ∈ Ico 0 H) :
    Tendsto (fun n => population n * covariance (survival S H b n) (survival S H c n)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (r b * r c * refreshXiCov M S.moves b (cutTest M (r b) (fun _ => 1))
        c (cutTest M (r c) (fun _ => 1)))) := by
  let q := unitReport d hb 1
  let z := unitReport d hc 1
  have he : reportEntry S q z = r b * r c * refreshXiCov M S.moves b
      (cutTest M (r b) (fun _ => 1)) c (cutTest M (r c) (fun _ => 1)) := by
    rw [reportEntry_expand_left S hrev q z, reportEntry_expand_right S hrev (q.unitCut M) z]
    have hq : q.coefficients M = (r b,0) := rfl
    have hz : z.coefficients M = (r c,0) := rfl
    simp only [hq,hz,zero_mul,add_zero,← mul_assoc]
    rfl
  rw [← he]
  exact statistic_covariance S hrev q z

end ParticleReview
