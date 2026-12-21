module

public import ParticleThresholdMatrix
public import ParticleFamilyHit

/-! # G2. Consistency of the fitted covariance of threshold reports

The same signed coefficients as in the joint Gaussian law act in
both slots. Estimation uses the observed product weights and live means
at the capped first strict hits, without conditioning on their success.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem measurable_fittedThresholdCov_apply (Q : Fin p → Report d H) (n : ℕ) (i j : Fin p) :
    Measurable (fun ω => fittedThresholdCov S Q n ω i j) := by
  have ha := measurable_fittedCoefficients S (Q i) n
  have hb := measurable_fittedCoefficients S (Q j) n
  have hu : Measurable (fun _ : Point d => (1:ℝ)) := measurable_const
  have hf := (Q i).measurable
  have hg := (Q j).measurable
  have hk {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g) :=
    measurable_familyCovarianceFit_hit S H (Q i).time (Q j).time hf hg n
  exact ((((ha.fst.mul hb.fst).mul (hk hu hu)).add
    ((ha.fst.mul hb.snd).mul (hk hu hg))).add
    ((ha.snd.mul hb.fst).mul (hk hf hu))).add
    ((ha.snd.mul hb.snd).mul (hk hf hg))

theorem measurable_fittedThresholdCov (Q : Fin p → Report d H) (n : ℕ) :
    Measurable (fittedThresholdCov S Q n) := by
  change Measurable (fun ω i j => fittedThresholdCov S Q n ω i j)
  exact Measurable.of_eval fun i => Measurable.of_eval fun j =>
    measurable_fittedThresholdCov_apply S Q n i j

/-- The expected squared error of each entry tends to zero. The list may
include any mix of the four threshold coordinates at arbitrary levels. -/
theorem fittedThresholdCov_limit (hrev : S.Reversible) (h : MarkedGramLLN S)
    (Q : Fin p → Report d H) (hQ : ∀ i, ∃ a, (Q i).kind = .threshold a) (i j : Fin p) :
    RowL2 M (fun n ω => fittedThresholdCov S Q n ω i j - reportCov S Q i j) := by
  obtain ⟨h₁,h₂⟩ := fittedCoefficients_limit S hrev (Q i) (hQ i)
  obtain ⟨h₃,h₄⟩ := fittedCoefficients_limit S hrev (Q j) (hQ j)
  have hu : Measurable (fun _ : Point d => (1:ℝ)) := measurable_const
  have bu : ∀ _ : Point d, |(1:ℝ)| ≤ 1 := fun _ => abs_one.le
  have hf := (Q i).measurable
  have hg := (Q j).measurable
  have bf := (Q i).bounded.choose_spec
  have bg := (Q j).bounded.choose_spec
  have hk {f g : Point d → ℝ} {C D : ℝ} (hf : Measurable f) (hg : Measurable g)
      (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :=
    familyCovarianceFit_hit S hrev h (Q i).time.2 (Q j).time.2 hf hg bf bg
  have h11 := h₁.scale h₃ (hk hu hu bu bu)
  have h12 := h₁.scale h₄ (hk hu hg bu bg)
  have h21 := h₂.scale h₃ (hk hf hu bf bu)
  have h22 := h₂.scale h₄ (hk hf hg bf bg)
  obtain ⟨a,ha⟩ := hQ i
  obtain ⟨b,hb⟩ := hQ j
  rw [reportCov_bilinear S hrev Q i j]
  simp only [Report.markedInput,ha,hb]
  exact ((h11.add_approx h12).add_approx h21).add_approx h22

theorem fittedThresholdCov_consistent (hrev : S.Reversible) (h : MarkedGramLLN S)
    (Q : Fin p → Report d H) (hQ : ∀ i, ∃ a, (Q i).kind = .threshold a)
    (i j : Fin p) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |fittedThresholdCov S Q n ω i j - reportCov S Q i j|}) atTop (𝓝 0) :=
  (fittedThresholdCov_limit S hrev h Q hQ i j).prob ε hε

end ParticleReview
