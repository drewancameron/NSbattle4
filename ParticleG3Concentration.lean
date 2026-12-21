module

public import ParticleFounderConcentration
public import ParticleG3Inference

/-! # G3. Concentration of a fitted contrast across founders

This uses the same observed coefficients as the threshold and total fit.
The variance condition refers to the selected contrast, allowing singular
matrices and repeated reports.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def g3ContrastScore (Q : Fin p → Report d H) (c : Fin p → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (a : Label n) :=
  ∑ i, c i * g3ReportScore S (Q i) n a ω

theorem g3ContrastScore_variance (Q : Fin p → Report d H) (c : Fin p → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    (∑ a, g3ContrastScore S Q c n ω a ^ 2) / population n =
      posteriorContrastVariance c (g3ReportCov S Q n ω) := by
  simp only [g3ContrastScore,sq,posteriorContrastVariance,g3ReportCov,
    ← mul_div_assoc,← Finset.sum_div,Finset.sum_mul,Finset.mul_sum]
  apply congrArg (· / _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem measurable_g3ContrastConcentration (Q : Fin p → Report d H) (c : Fin p → ℝ) (n : ℕ) :
    Measurable (fun ω => founderConcentration (g3ContrastScore S Q c n ω)) := by
  have hs a : Measurable (fun ω => g3ContrastScore S Q c n ω a ^ 2) :=
    (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_g3ReportScore S (Q i) n a).const_mul (c i)).pow_const _
  exact Finset.measurable_fun_sum _ fun a _ =>
    ((hs a).div (Finset.measurable_fun_sum _ fun b _ => hs b)).pow_const _

private theorem report_score_bound (hrev : S.Reversible) (hH : 0 ≤ H)
    (q : Report d H) (hq : q.kind ≠ .record) :
    ∃ B : ℝ, ∀ n ω a, |g3ReportScore S q n a ω| ≤
      B * familyRecordCount S n (completed n H) a ω := by
  obtain ⟨ha,hb⟩ := g3Coefficients_limit S hrev q hq
  obtain ⟨C,hC⟩ := ha.1
  obtain ⟨D,hD⟩ := hb.1
  obtain ⟨U,hU⟩ := g3Observed_score S hH .cut (f := fun _ => 1) measurable_const
    (fun _ => abs_one.le)
  obtain ⟨W,hW⟩ := g3Observed_score S hH q.g3Kind q.measurable q.bounded.choose_spec
  refine ⟨C*U+D*W,fun n ω a => ?_⟩
  have h₁ := hU.horizon_bound n ω (g3ReadTime_mem S q.time.2 .cut n ω).2 a
  have h₂ := hW.horizon_bound n ω (g3ReadTime_mem S q.time.2 q.g3Kind n ω).2 a
  unfold g3ReportScore
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc D]
  exact add_le_add (mul_le_mul (hC n ω) h₁ (abs_nonneg _) ((abs_nonneg _).trans (hC n ω)))
    (mul_le_mul (hD n ω) h₂ (abs_nonneg _) ((abs_nonneg _).trans (hD n ω)))

/-- For a positive-variance contrast of capped strict reports and exact
completed totals, the zero-score event vanishes and N times the sum of
squared founder shares is bounded in probability. -/
theorem g3FounderConcentration_rate (hrev : S.Reversible) (hH : 0 ≤ H)
    (Q : Fin p → Report d H) (hQ : ∀ i, (Q i).kind ≠ .record) (c : Fin p → ℝ)
    (hv : 0 < posteriorContrastVariance c (reportCov S Q)) :
    let s := g3ContrastScore S Q c
    Tendsto (fun n => runLaw M.toSamplerData n {ω | (∑ a, s n ω a ^ 2) = 0}) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | K ≤ population n * founderConcentration (s n ω)} ≤ ε := by
  intro s
  choose B hB using fun i => report_score_bound S hrev hH (Q i) (hQ i)
  apply founderConcentration_rate S hH s (B := ∑ i, |c i| * B i) _ hv
  · simp_rw [s,g3ContrastScore_variance]
    exact posteriorContrastVariance_consistent c (C := g3ReportCov S Q) fun i j =>
      ⟨fun n => measurable_g3ReportCov_apply S Q n i j,(g3ReportCov_limit S hrev Q hQ i j).prob⟩
  intro n ω a
  unfold s g3ContrastScore
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB i n ω a) (abs_nonneg _)

end ParticleReview
