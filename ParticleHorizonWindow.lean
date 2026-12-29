module

public import ParticleHorizonInference
public import ParticleHorizonDiagonal
import all CompletedEvidenceLLN
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # One window for the deterministic and fitted normalizations

The two laws have a common standard normal target. For relative
consistency it suffices to test the countable thresholds 1/(j+1).
The product of these observations is first countable, so a single
interval works for every field of the evidence limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private abbrev Stats := ℝ × ℝ × ℝ × (ℕ → ℝ≥0∞) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ

private def targetStats : Stats :=
  let Q : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 1).map id, inferInstance⟩
  (0,0,1,0,Q,Q)

private theorem measurable_fit (n : ℕ) {j : Noise M.toSamplerData n → ℕ} (hm : Measurable j) :
    Measurable (fun ω => g3EvidenceSE M n (j ω) ω) := by
  have hf := (EvidenceBounds.likelihood M).meas
  exact (measurable_g3TotalCov_at_index (.gaussian M) hf hf n hm).sqrt.div_const _

set_option maxHeartbeats 600000 in
private def stats (n : ℕ) (j : Noise M.toSamplerData n → ℕ) (hm : Measurable j)
    (t : ℝ) : Stats :=
  let μ := runLaw M.toSamplerData n
  let Y := fun ω => total M.toSamplerData n ω (j ω)
  let X := fun ω => Real.sqrt (population n) * (Y ω - M.evidence)
  let v := evidenceAsymptoticVariance M t
  let w := variance Y μ
  let P (f : Noise M.toSamplerData n → ℝ) (hf : Measurable f) : ProbabilityMeasure ℝ :=
    ⟨μ.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
  have hY : Measurable Y := measurable_total_randomIndex _ n j hm
  (∫ ω, X ω ∂μ, population n * w - v, population n * w / v,
    fun i : ℕ => μ {ω | 1 / (i+1:ℝ) ≤ |(g3EvidenceVariance M n (j ω) ω / population n) / w - 1|},
    P (fun ω => X ω / Real.sqrt v) (((hY.sub_const _).const_mul _).div_const _),
    P (fun ω => (Y ω - M.evidence) / g3EvidenceSE M n (j ω) ω)
      ((hY.sub_const _).div (measurable_fit M n hm)))

set_option maxHeartbeats 600000 in
private theorem evidence_iff {k : EventRule M} (hm : ∀ n, Measurable (k n)) {u : ℕ → ℝ} :
    EvidenceLimits M k u ↔
    Tendsto (fun n => stats M n (k n) (hm n) (u n)) atTop (𝓝 targetStats) := by
  constructor
  · intro h
    have hr : Tendsto (fun n (i : ℕ) => runLaw M.toSamplerData n {ω |
      1 / (i+1:ℝ) ≤ |(g3EvidenceVariance M n (k n ω) ω / population n) /
        variance (evidenceAt M k n) (runLaw M.toSamplerData n) - 1|})
      atTop (𝓝 0) := tendsto_pi_nhds.mpr (fun i => h.ratio (1 / (i+1:ℝ)) (by positivity))
    exact h.bias.prodMk_nhds (h.variance.prodMk_nhds (h.scale.prodMk_nhds
      (hr.prodMk_nhds (h.clt.tendsto.prodMk_nhds h.pivot.tendsto))))
  · intro h
    have h' := h.snd_nhds.snd_nhds.snd_nhds
    have hY (n) := measurable_evidenceAt hm n
    refine ⟨h.fst_nhds,h.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds.fst_nhds,?_,
      ⟨fun n => ((((hY n).sub_const _).const_mul _).div_const _).aemeasurable,
        aemeasurable_id,h'.snd_nhds.fst_nhds⟩,
      ⟨fun n => (((hY n).sub_const _).div (measurable_fit M n (hm n))).aemeasurable,
        aemeasurable_id,h'.snd_nhds.snd_nhds⟩⟩
    intro ε hε
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt hε
    have hh := tendsto_pi_nhds.mp h'.fst_nhds i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => bot_le) (fun _ => measure_mono (fun _ hw => hi.le.trans hw))

/-- The premise refers only to sequences tending to a finite time. In
the conclusion no limit of the reference times is required. -/
theorem evidence_window
    (J : ℝ → EventRule M) (hm : ∀ x n, Measurable (J x n))
    (h : ∀ u : ℕ → ℝ, (∀ n, 1 ≤ u n) → ∀ x, 1 ≤ x → Tendsto u atTop (𝓝 x) →
      EvidenceLimits M (fun n => J (u n) n) u) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc 1 (b n:ℝ)) →
        EvidenceLimits M (fun n => J (u n) n) u := by
  let F := fun n x => stats M n (J x n) (hm x n) x
  obtain ⟨b,hb,ht,hl⟩ := growing_interval (F := F) (y := targetStats)
    (fun u hu x hx hh => (evidence_iff M (fun n => hm (u n) n)).mp (h u hu x hx hh))
  exact ⟨b,hb,ht,fun u hu => (evidence_iff M (fun n => hm (u n) n)).mpr (hl u hu)⟩

end ParticleReview.Shrinking
