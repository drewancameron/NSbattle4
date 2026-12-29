module

public import ParticleTimeAllRates
public import ParticleTimeFitInterval

/-! # Inverting the fitted upper tail with a finite-row Gaussian coefficient

The fitted parameters are fixed while the candidate time varies. The
finite-row construction needs only the dimension bound. The distributional
limit gives asymptotic coverage at the true positive crossing.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {α β : ℝ}

/-- On every stream the whole accepted set is a nonempty closed interval
with finite endpoints when both probability thresholds are interior. -/
theorem upper_interval (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : ℝ, l ≤ r ∧ {s : ℝ | upper M δ (fun _ => s) n ω ∈ Icc α β} = Icc l r :=
  mesh_fit_interval M hdim δ n ω (parameter M δ n ω) hα hle hβ

/-- The two extreme accepted times can be selected measurably, even at
a zero pilot or a zero fitted evidence variance. -/
theorem measurable_interval (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ)
    (n : ℕ) (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : Noise M.toSamplerData n → ℝ, Measurable l ∧ Measurable r ∧
      ∀ ω, l ω ≤ r ω ∧
        {s : ℝ | upper M δ (fun _ => s) n ω ∈ Icc α β} = Icc (l ω) (r ω) :=
  measurable_interval_of_antitone (fun s => upper M δ (fun _ => s) n)
    (fun _ => measurable_upper M δ _ hdim n)
    (fun ω => mesh_fit_antitone M δ n ω (parameter M δ n ω))
    (fun ω => upper_interval M hdim δ n ω hα hle hβ)

/-- Coverage of the acceptance test includes the boundary probabilities. -/
theorem coverage (hr : Regime M δ t)
    (hα : 0 ≤ α) (hle : α ≤ β) (hβ : β ≤ 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | upper M δ t n ω ∈ Icc α β}) atTop (𝓝 (β - α)) :=
  unit_draw_coverage (measurable_upper M δ t hr.2.2.2) (all_rates M δ t hr) hα hle hβ

/-- Invert the test on every row and evaluate coverage at the exact crossing. -/
theorem interval_coverage (hr : Regime M δ t)
    (hα : 0 < α) (hle : α ≤ β) (hβ : β < 1) :
    ∃ l r : ∀ n, Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (l n) ∧ Measurable (r n) ∧ ∀ ω, l n ω ≤ r n ω ∧
        {s : ℝ | upper M δ (fun _ => s) n ω ∈ Icc α β} = Icc (l n ω) (r n ω)) ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real
        {ω | t n ∈ Icc (l n ω) (r n ω)}) atTop (𝓝 (β - α)) := by
  choose l r hlr using fun n => measurable_interval M hr.2.2.2 δ n hα hle hβ
  refine ⟨l,r,hlr,(coverage M hr hα.le hle hβ.le).congr fun n =>
    congrArg (runLaw M.toSamplerData n).real ?_⟩
  exact Set.ext fun ω => Set.ext_iff.mp ((hlr n).2.2 ω).2 (t n)

/-- Equal-tailed 95% interval, keeping both endpoints of any flat part
of the fitted distribution accepted by the test. -/
theorem interval_95 (hr : Regime M δ t) :
    ∃ l r : ∀ n, Noise M.toSamplerData n → ℝ,
      (∀ n, Measurable (l n) ∧ Measurable (r n) ∧ ∀ ω, l n ω ≤ r n ω ∧
        {s : ℝ | upper M δ (fun _ => s) n ω ∈ Icc (1/40) (39/40)} = Icc (l n ω) (r n ω)) ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real
        {ω | t n ∈ Icc (l n ω) (r n ω)}) atTop (𝓝 (19/20)) := by
  rw [show (19:ℝ)/20 = 39/40 - 1/40 by norm_num]
  exact interval_coverage M hr (by norm_num) (by norm_num) (by norm_num)

end ParticleReview.Shrinking.TimeClosure
