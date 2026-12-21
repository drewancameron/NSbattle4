module

public import ParticleG3Reports
public import ParticleReportMatrix
public import ParticleReportPivot

/-! # Inference from one positive semidefinite matrix of threshold and total scores -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped Matrix.Norms.Elementwise
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

private theorem input_eq (q : Report d H) (hq : q.kind ≠ .record) :
    (q.markedInput M).time = q.time ∧
    reportCurve S (q.markedInput M) = g3Response S q.g3Kind q.mark q.time := by
  cases hk : q.kind with
  | record => exact (hq hk).elim
  | threshold i =>
    simp [Report.markedInput,Report.record,Report.g3Kind,hk,g3Response]
    funext s
    rfl
  | total =>
    simp [Report.markedInput,Report.g3Kind,hk,g3Response]
    funext s
    simp [reportCurve,hk]

private theorem target_expand (hrev : S.Reversible) (Q : Fin p → Report d H)
    (i j : Fin p) (hi : (Q i).kind ≠ .record) (hj : (Q j).kind ≠ .record) :
    let q := Q i
    let z := Q j
    let a := q.coefficients M
    let b := z.coefficients M
    let K := fun l f r g => g3Target S l f r g q.time z.time
    let e : Point d → ℝ := fun _ => 1
    reportCov S Q i j =
      a.1 * b.1 * K .cut e .cut e + a.1 * b.2 * K .cut e z.g3Kind z.mark +
      a.2 * b.1 * K q.g3Kind q.mark .cut e + a.2 * b.2 * K q.g3Kind q.mark z.g3Kind z.mark := by
  obtain ⟨ht,hf⟩ := input_eq S _ hi
  obtain ⟨hu,hg⟩ := input_eq S _ hj
  rw [reportCov_bilinear S hrev Q i j]
  simp only [reportEntry,ht,hu,hf,hg]
  rfl

theorem g3ReportCov_limit (hrev : S.Reversible) (Q : Fin p → Report d H)
    (hQ : ∀ i, (Q i).kind ≠ .record) (i j : Fin p) :
    RowL2 M (fun n ω => g3ReportCov S Q n ω i j - reportCov S Q i j) := by
  obtain ⟨h₁,h₂⟩ := g3Coefficients_limit S hrev (Q i) (hQ i)
  obtain ⟨h₃,h₄⟩ := g3Coefficients_limit S hrev (Q j) (hQ j)
  have hu : Measurable (fun _ : Point d => (1:ℝ)) := measurable_const
  have bu : ∀ _ : Point d, |(1:ℝ)| ≤ 1 := fun _ => abs_one.le
  have hf := (Q i).measurable
  have hg := (Q j).measurable
  have bf := (Q i).bounded.choose_spec
  have bg := (Q j).bounded.choose_spec
  have hk (l r : G3Kind) {f g : Point d → ℝ} {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
      (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
      RowL2 M (fun n ω => g3ReadGram S H (Q i).time (Q j).time l f r g n ω -
        g3Target S l f r g (Q i).time (Q j).time) :=
    g3Gram_read S hrev (Q i).time.2 (Q j).time.2 l r hf hg bf bg
  have h11 := h₁.scale h₃ (hk .cut .cut hu hu bu bu)
  have h12 := h₁.scale h₄ (hk .cut (Q j).g3Kind hu hg bu bg)
  have h21 := h₂.scale h₃ (hk (Q i).g3Kind .cut hf hu bf bu)
  have h22 := h₂.scale h₄ (hk (Q i).g3Kind (Q j).g3Kind hf hg bf bg)
  simp_rw [g3ReportCov_expand S Q _ _ i j,target_expand S hrev Q i j (hQ i) (hQ j)]
  exact ((h11.add_approx h12).add_approx h21).add_approx h22

theorem g3ReportCov_matrix (hrev : S.Reversible) (Q : Fin p → Report d H)
    (hQ : ∀ i, (Q i).kind ≠ .record) :
    RowL2 M (fun n ω => ‖g3ReportCov S Q n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖g3ReportCov S Q n ω - population n • actualReportCov S Q n‖) :=
  reportCov_matrix_limit S hrev Q (C := g3ReportCov S Q)
    (measurable_g3ReportCov_apply S Q) (g3ReportCov_limit S hrev Q hQ)

/-- One run estimates the full covariance of any finite list of the four
capped strict threshold reports and exact completed marked totals. The
positive variance assumption is needed only for the selected contrast. -/
theorem jointGenealogicalInference (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H)
    (hQ : ∀ i, (Q i).kind ≠ .record) :
    let C := g3ReportCov S Q
    (∀ n ω, (C n ω).PosSemidef) ∧
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) ∧
    RowL2 M (fun n ω => ‖C n ω - reportCov S Q‖) ∧
    RowL2 M (fun n ω => ‖C n ω - population n • actualReportCov S Q n‖) ∧
    ∀ a : Fin p → ℝ, 0 < posteriorContrastVariance a (reportCov S Q) →
      PosteriorConsistent M (fun n ω => (posteriorContrastVariance a (C n ω) / population n) /
        variance (reportContrast S Q a n) (runLaw M.toSamplerData n)) 1 ∧
      TendstoInDistribution (reportPivot S Q a C) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 1) := by
  obtain ⟨hs,hc,_⟩ := jointCLT S hrev hH Q
  obtain ⟨hl,hr⟩ := g3ReportCov_matrix S hrev Q hQ
  have he (i j) : PosteriorConsistent M (fun n ω => g3ReportCov S Q n ω i j) (reportCov S Q i j) :=
    ⟨fun n => measurable_g3ReportCov_apply S Q n i j,(g3ReportCov_limit S hrev Q hQ i j).prob⟩
  exact ⟨g3ReportCov_posSemidef S Q,hs,hc,hl,hr,fun a ha =>
    ⟨reportContrast_ratio S hrev Q (C := g3ReportCov S Q) he a ha,
     reportPivot_standardNormal S hrev hH Q (C := g3ReportCov S Q) he a ha⟩⟩

end ParticleReview
