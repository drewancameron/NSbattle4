module

public import ParticleHorizonClockLaw
public import ParticleHorizonDiagonal
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # A growing interval for the physical clock and its family pivot

One sequence of upper endpoints works for all deterministic observation
times eventually inside the interval. The endpoints may diverge arbitrarily
slowly. No rate of growth is asserted. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Countably many error thresholds suffice for relative consistency
of the family estimator. -/
private abbrev ClockStats := ℝ × ℝ × ℝ × (ℕ → ℝ≥0∞) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ

private def clockTarget : ClockStats :=
  let Q : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 1).map id, inferInstance⟩
  (0,0,1,0,Q,Q)

private def clockStats (n : ℕ) (t : ℝ) : ClockStats :=
  let μ := runLaw M.toSamplerData n
  let X := fun ω => physicalClockError S n ω t
  let v := cutVariance S t
  let w := variance (fun ω => physicalClock S n ω t) μ
  let P (f : Noise M.toSamplerData n → ℝ) (hf : Measurable f) : ProbabilityMeasure ℝ :=
    ⟨μ.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩
  have hX := measurable_physicalClockError S n t
  (∫ ω, X ω ∂μ, population n * w - v, population n * w / v,
    fun i : ℕ => μ {ω | 1 / (i+1:ℝ) ≤ |(clockFit S n ω t / population n) / w - 1|},
    P (fun ω => X ω / Real.sqrt v) (hX.div_const _),
    P (fun ω => X ω / Real.sqrt (clockFit S n ω t)) (hX.div (measurable_clockFit S n t).sqrt))

private theorem clock_iff {u : ℕ → ℝ} :
    ClockLimits S u ↔ Tendsto (fun n => clockStats S n (u n)) atTop (𝓝 clockTarget) := by
  constructor
  · intro h
    have hr : Tendsto (fun n (i : ℕ) => runLaw M.toSamplerData n {ω |
      1 / (i+1:ℝ) ≤ |(clockFit S n ω (u n) / population n) /
        variance (fun ζ => physicalClock S n ζ (u n)) (runLaw M.toSamplerData n) - 1|})
      atTop (𝓝 0) := tendsto_pi_nhds.mpr (fun i => h.ratio (1 / (i+1:ℝ)) (by positivity))
    exact h.bias.prodMk_nhds (h.variance.prodMk_nhds (h.scale.prodMk_nhds
      (hr.prodMk_nhds (h.clt.tendsto.prodMk_nhds h.pivot.tendsto))))
  · intro h
    have h' := h.snd_nhds.snd_nhds.snd_nhds
    have hX n := measurable_physicalClockError S n (u n)
    refine ⟨h.fst_nhds,h.snd_nhds.fst_nhds,h.snd_nhds.snd_nhds.fst_nhds,?_,
      ⟨fun n => ((hX n).div_const _).aemeasurable,aemeasurable_id,h'.snd_nhds.fst_nhds⟩,
      ⟨fun n => ((hX n).div (measurable_clockFit S n (u n)).sqrt).aemeasurable,
        aemeasurable_id,h'.snd_nhds.snd_nhds⟩⟩
    intro ε hε
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt hε
    have hh := tendsto_pi_nhds.mp h'.fst_nhds i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => bot_le) (fun _ => measure_mono (fun _ hw => hi.le.trans hw))

/-- On the original row of every reversible schedule, the current physical
log clock has a standard normal limit with either the deterministic
backward variance or the observed G1 fit. The interval also gives true
variance convergence, relative consistency and vanishing scaled bias. -/
theorem growing_clock (hrev : S.Reversible) :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc 1 (b n : ℝ)) → ClockLimits S u := by
  obtain ⟨b,hb,ht,hl⟩ := growing_interval (F := clockStats S) (y := clockTarget)
    (fun u hu x hx h => (clock_iff S).mp (clock_local_inference S hrev
      (fun n => zero_le_one.trans (hu n)) (zero_lt_one.trans_le hx) h))
  exact ⟨b,hb,ht,fun u hu => (clock_iff S).mpr (hl u hu)⟩

end ParticleReview.Shrinking
