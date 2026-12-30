module

public import Challenge
public import ParticleAdaptiveRawTransfer
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Transfer of a root-population report across a rare disagreement

Two bounded reports on the same rows that differ on an event of probability
`o(1/N)` share the Gaussian weak limit, the vanishing scaled bias and the
limit of `N` times the actual variance. The disagreement event is exactly
`{X ≠ Y}`. No conditioning and no independence enter. The weak law needs
only vanishing probability. The scaled bias needs `√N` times the
probability to vanish. The variance uses the full rate. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Mix

/-- A report with centre `c`: measurable on every row, Gaussian weak limit
of variance `V` on the root-population scale, vanishing scaled bias and
`N` times the actual variance tending to `V`. -/
def Report {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (Y : ∀ n, Ω n → ℝ) (c V : ℝ) : Prop :=
  (∀ n, Measurable (Y n)) ∧
  TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - c)) atTop id μ
    (gaussianReal 0 V.toNNReal) ∧
  Tendsto (fun n => Real.sqrt (population n) * ((∫ ζ, Y n ζ ∂μ n) - c)) atTop (𝓝 0) ∧
  Tendsto (fun n => population n * variance (Y n) (μ n)) atTop (𝓝 V)

/-- Two functions with a common almost sure bound have means differing by
at most twice the bound times the probability that they differ. -/
theorem integral_gap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ᵐ ω ∂μ, |f ω| ≤ C) (bg : ∀ᵐ ω ∂μ, |g ω| ≤ C) :
    |(∫ ω, g ω ∂μ) - ∫ ω, f ω ∂μ| ≤ 2 * C * μ.real {ω | f ω ≠ g ω} := by
  have hE : MeasurableSet {ω | f ω ≠ g ω} := (measurableSet_eq_fun hf hg).compl
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C bf
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C bg
  rw [← integral_sub hgi hfi, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (g := Set.indicator {ω | f ω ≠ g ω} fun _ => 2 * C)
    ((integrable_const _).indicator hE) ?_).trans_eq ?_
  · filter_upwards [bf, bg] with ω h1 h2
    by_cases h : f ω = g ω
    · rw [Set.indicator_of_notMem (by simpa using h), h, sub_self, norm_zero]
    · rw [Set.indicator_of_mem (show ω ∈ {ω | f ω ≠ g ω} from h), Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith)
  · rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]

/-- A common almost sure bound controls the mean. -/
theorem abs_integral_le_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ} (bf : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    |∫ ω, f ω ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := f) (integrable_const C) bf
  simpa [Real.norm_eq_abs] using h

/-- Bounded reports differing with probability `o(1/N)` have the same weak
limit, scaled bias limit and scaled actual variance limit. -/
theorem Report.transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {c V B : ℝ} (h : Report μ X c V)
    (hm : ∀ n, Measurable (Y n)) (bx : ∀ n, ∀ᵐ ω ∂μ n, |X n ω| ≤ B)
    (byy : ∀ n, ∀ᵐ ω ∂μ n, |Y n ω| ≤ B)
    (hr : Tendsto (fun n => population n * (μ n).real {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) :
    Report μ Y c V := by
  obtain ⟨hX, hweak, hbias, hvar⟩ := h
  have hB : 0 ≤ B := by
    obtain ⟨ω, hω⟩ := (bx 0).exists
    exact (abs_nonneg _).trans hω
  have hN (n : ℕ) : (1 : ℝ) ≤ population n := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    unfold population
    linarith
  have hE (n : ℕ) : MeasurableSet {ω | X n ω ≠ Y n ω} :=
    (measurableSet_eq_fun (hX n) (hm n)).compl
  have hp0 (n : ℕ) : 0 ≤ (μ n).real {ω | X n ω ≠ Y n ω} := measureReal_nonneg
  have hp : Tendsto (fun n => (μ n).real {ω | X n ω ≠ Y n ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr hp0
      fun n => le_mul_of_one_le_left (hp0 n) (hN n)
  have hmean (n : ℕ) :
      |(∫ ω, Y n ω ∂μ n) - ∫ ω, X n ω ∂μ n| ≤ 2 * B * (μ n).real {ω | X n ω ≠ Y n ω} :=
    integral_gap (hX n) (hm n) (bx n) (byy n)
  refine ⟨hm, ?_, ?_, ?_⟩
  · refine tendstoInDistribution_of_agreement hweak
      (fun n => ((hm n).sub_const c).const_mul _) hE hp fun n => ?_
    refine ae_of_all _ fun ω hω => ?_
    have he : X n ω = Y n ω := not_not.mp hω
    rw [he]
  · have hgap : Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ω, Y n ω ∂μ n) - ∫ ω, X n ω ∂μ n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hr.const_mul (2 * B)) (fun _ => norm_nonneg _) fun n => ?_
      have hs0 : 0 ≤ Real.sqrt (population n) := Real.sqrt_nonneg _
      have hs : Real.sqrt (population n) ≤ population n := by
        have h1 : Real.sqrt (population n) ≤ Real.sqrt (population n) * Real.sqrt (population n) :=
          le_mul_of_one_le_left hs0 (Real.one_le_sqrt.mpr (hN n))
        rwa [Real.mul_self_sqrt (zero_le_one.trans (hN n))] at h1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
      calc Real.sqrt (population n) * |(∫ ω, Y n ω ∂μ n) - ∫ ω, X n ω ∂μ n|
          ≤ population n * (2 * B * (μ n).real {ω | X n ω ≠ Y n ω}) :=
            mul_le_mul hs (hmean n) (abs_nonneg _) (zero_le_one.trans (hN n))
        _ = 2 * B * (population n * (μ n).real {ω | X n ω ≠ Y n ω}) := by ring
    have hsum := hbias.add hgap
    rw [add_zero] at hsum
    refine hsum.congr fun n => ?_
    ring
  · have hgap : Tendsto (fun n => population n *
        (variance (Y n) (μ n) - variance (X n) (μ n))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hr.const_mul (6 * B ^ 2)) (fun _ => norm_nonneg _) fun n => ?_
      have hN0 : 0 ≤ population n := zero_le_one.trans (hN n)
      have hXL : MemLp (X n) 2 (μ n) :=
        (MemLp.of_bound (hX n).aestronglyMeasurable B (bx n)).mono_exponent le_top
      have hYL : MemLp (Y n) 2 (μ n) :=
        (MemLp.of_bound (hm n).aestronglyMeasurable B (byy n)).mono_exponent le_top
      have hsq {f : Ω n → ℝ} (bf : ∀ᵐ ω ∂μ n, |f ω| ≤ B) :
          ∀ᵐ ω ∂μ n, |(f ^ 2) ω| ≤ B ^ 2 := by
        filter_upwards [bf] with ω hω
        rw [Pi.pow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      have hsub : {ω | (X n ^ 2) ω ≠ (Y n ^ 2) ω} ⊆ {ω | X n ω ≠ Y n ω} := by
        intro ω hω he
        exact hω (by simp only [Pi.pow_apply, he])
      have hsecond : |(∫ ω, (Y n ^ 2) ω ∂μ n) - ∫ ω, (X n ^ 2) ω ∂μ n| ≤
          2 * B ^ 2 * (μ n).real {ω | X n ω ≠ Y n ω} :=
        (integral_gap ((hX n).pow_const 2) ((hm n).pow_const 2) (hsq (bx n))
          (hsq (byy n))).trans
          (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity))
      have hfirst : |(∫ ω, Y n ω ∂μ n) ^ 2 - (∫ ω, X n ω ∂μ n) ^ 2| ≤
          4 * B ^ 2 * (μ n).real {ω | X n ω ≠ Y n ω} := by
        have hadd : |(∫ ω, Y n ω ∂μ n) + ∫ ω, X n ω ∂μ n| ≤ 2 * B :=
          (abs_add_le _ _).trans
            (by linarith [abs_integral_le_bound (byy n), abs_integral_le_bound (bx n)])
        rw [sq_sub_sq, abs_mul]
        calc |(∫ ω, Y n ω ∂μ n) + ∫ ω, X n ω ∂μ n| * |(∫ ω, Y n ω ∂μ n) - ∫ ω, X n ω ∂μ n|
            ≤ 2 * B * (2 * B * (μ n).real {ω | X n ω ≠ Y n ω}) :=
              mul_le_mul hadd (hmean n) (abs_nonneg _) (by positivity)
          _ = 4 * B ^ 2 * (μ n).real {ω | X n ω ≠ Y n ω} := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hN0, variance_eq_sub hYL, variance_eq_sub hXL]
      have hsplit : |(∫ ω, (Y n ^ 2) ω ∂μ n) - (∫ ω, Y n ω ∂μ n) ^ 2 -
          ((∫ ω, (X n ^ 2) ω ∂μ n) - (∫ ω, X n ω ∂μ n) ^ 2)| ≤
          6 * B ^ 2 * (μ n).real {ω | X n ω ≠ Y n ω} := by
        have hre : (∫ ω, (Y n ^ 2) ω ∂μ n) - (∫ ω, Y n ω ∂μ n) ^ 2 -
            ((∫ ω, (X n ^ 2) ω ∂μ n) - (∫ ω, X n ω ∂μ n) ^ 2) =
            ((∫ ω, (Y n ^ 2) ω ∂μ n) - ∫ ω, (X n ^ 2) ω ∂μ n) -
            ((∫ ω, Y n ω ∂μ n) ^ 2 - (∫ ω, X n ω ∂μ n) ^ 2) := by ring
        rw [hre]
        exact (abs_sub _ _).trans (by linarith)
      calc population n * |(∫ ω, (Y n ^ 2) ω ∂μ n) - (∫ ω, Y n ω ∂μ n) ^ 2 -
            ((∫ ω, (X n ^ 2) ω ∂μ n) - (∫ ω, X n ω ∂μ n) ^ 2)|
          ≤ population n * (6 * B ^ 2 * (μ n).real {ω | X n ω ≠ Y n ω}) :=
            mul_le_mul_of_nonneg_left hsplit hN0
        _ = 6 * B ^ 2 * (population n * (μ n).real {ω | X n ω ≠ Y n ω}) := by ring
    have hsum := hvar.add hgap
    rw [add_zero] at hsum
    refine hsum.congr fun n => ?_
    ring

end ParticleReview.Mix
