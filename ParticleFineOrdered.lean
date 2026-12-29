module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Ordered sequences with a common limit in distribution

`fine_ordered` is a generic sandwich criterion. Two real random variables on
row-dependent probability spaces satisfy `X n ≤ Y n` on every stream and
converge in distribution to the same probability law `ν`. Then `Y n - X n`
tends to zero in probability.

No continuity of `ν` and no measurability beyond that carried by
`TendstoInDistribution` is assumed. The proof uses two bounded continuous
tests. The clamp `fineClamp M` is nondecreasing and equals the identity on
`[-M, M]`, so its expectations control the difference on a compact interval.
The tail test `fineTailFun m` dominates the indicator of `{m + 1 ≤ |t|}` and
its `ν`-integral tends to zero, which gives tightness. On every stream

`1_{ε ≤ |Y - X|} ≤ τ_m(X) + τ_m(Y) + (c_{m+1}(Y) - c_{m+1}(X)) / ε`

and the expectation of the right side converges to `2 ∫ τ_m dν`. -/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace ParticleReview.Shrinking

/-- A continuous tail test: zero on `|t| ≤ m`, one on `m + 1 ≤ |t|`. -/
private def fineTailFun (m t : ℝ) : ℝ := max 0 (min 1 (|t| - m))

/-- The clamp of a real number to `[-M, M]`. -/
private def fineClamp (M t : ℝ) : ℝ := max (-M) (min M t)

private lemma continuous_fineTailFun (m : ℝ) : Continuous (fineTailFun m) :=
  continuous_const.max (continuous_const.min (continuous_abs.sub continuous_const))

private lemma continuous_fineClamp (M : ℝ) : Continuous (fineClamp M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma fineTailFun_nonneg (m t : ℝ) : 0 ≤ fineTailFun m t := le_max_left _ _

private lemma fineTailFun_le_one (m t : ℝ) : fineTailFun m t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma abs_fineTailFun_le (m t : ℝ) : |fineTailFun m t| ≤ 1 := by
  rw [abs_of_nonneg (fineTailFun_nonneg m t)]
  exact fineTailFun_le_one m t

private lemma fineTailFun_eq_zero {m t : ℝ} (h : |t| ≤ m) : fineTailFun m t = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

private lemma fineTailFun_eq_one {m t : ℝ} (h : m + 1 ≤ |t|) : fineTailFun m t = 1 := by
  unfold fineTailFun
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma abs_fineClamp_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |fineClamp M t| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma fineClamp_mono (M : ℝ) {x y : ℝ} (h : x ≤ y) : fineClamp M x ≤ fineClamp M y :=
  max_le_max le_rfl (min_le_min le_rfl h)

private lemma fineClamp_eq {M t : ℝ} (h : |t| ≤ M) : fineClamp M t = t := by
  unfold fineClamp
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- The pointwise domination behind `fine_ordered`. -/
private lemma fine_ordered_pointwise {m ε x y : ℝ} (he : 0 < ε) (hxy : x ≤ y)
    (h : ε ≤ |y - x|) :
    1 ≤ fineTailFun m x + fineTailFun m y +
      (fineClamp (m + 1) y - fineClamp (m + 1) x) / ε := by
  have hc : 0 ≤ (fineClamp (m + 1) y - fineClamp (m + 1) x) / ε :=
    div_nonneg (sub_nonneg.2 (fineClamp_mono _ hxy)) he.le
  have hx0 := fineTailFun_nonneg m x
  have hy0 := fineTailFun_nonneg m y
  rcases le_or_gt (m + 1) |x| with hx | hx
  · rw [fineTailFun_eq_one hx]
    linarith
  rcases le_or_gt (m + 1) |y| with hy | hy
  · rw [fineTailFun_eq_one hy]
    linarith
  rw [fineClamp_eq hx.le, fineClamp_eq hy.le]
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at h
  have : 1 ≤ (y - x) / ε := (one_le_div he).2 h
  linarith

/-- The tail tests have vanishing integral under any probability law. -/
private lemma fineTailFun_integral_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (fun m : ℕ => ∫ t, fineTailFun m t ∂ν) atTop (𝓝 0) := by
  have hpt : ∀ t : ℝ, Tendsto (fun m : ℕ => fineTailFun m t) atTop (𝓝 0) := by
    intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with m hm
    exact (fineTailFun_eq_zero ((Nat.le_ceil _).trans (Nat.cast_le.2 hm))).symm
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun (m : ℕ) t => fineTailFun m t) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun m => (continuous_fineTailFun m).aestronglyMeasurable) (integrable_const 1)
    (fun m => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]
      exact abs_fineTailFun_le _ _)
    (ae_of_all _ hpt)
  simpa using h

/-- Expectations of a bounded continuous real test along a sequence converging
in distribution. -/
private lemma fine_integral_tendsto {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hx : TendstoInDistribution X atTop id μ ν) {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ t, |f t| ≤ C) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂μ n) atTop (𝓝 (∫ t, f t ∂ν)) := by
  have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hx.forall_aemeasurable hx.aemeasurable_limit).mp hx
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf C fun t => by
      rw [Real.norm_eq_abs]
      exact hC t)
  simpa using h

/-- A bounded continuous test of an almost everywhere measurable real function
is integrable under a finite measure. -/
private lemma fine_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ) {f : ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ t, |f t| ≤ C) : Integrable (fun ω => f (X ω)) μ :=
  Integrable.of_bound (hf.measurable.comp_aemeasurable hX).aestronglyMeasurable C
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact hC _)

/-- **Ordered sequences with a common limit.** If `X n ≤ Y n` on every stream
and both sequences converge in distribution to the same probability law, then
`Y n - X n` tends to zero in probability. -/
theorem fine_ordered {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {X Y : ∀ n, Ω n → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hx : TendstoInDistribution X atTop id μ ν) (hy : TendstoInDistribution Y atTop id μ ν)
    (hle : ∀ n ω, X n ω ≤ Y n ω) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ |Y n ω - X n ω|}) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n => (μ n).real {ω | ε ≤ |Y n ω - X n ω|}) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le measureReal_nonneg,
      fun η hη => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∫ t, fineTailFun m t ∂ν < η / 2 :=
      ((fineTailFun_integral_tendsto ν).eventually_lt_const (half_pos hη)).exists
    have hM : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have hA := fine_integral_tendsto μ hx (continuous_fineTailFun m) 1 (abs_fineTailFun_le m)
    have hB := fine_integral_tendsto μ hy (continuous_fineTailFun m) 1 (abs_fineTailFun_le m)
    have hCx := fine_integral_tendsto μ hx (continuous_fineClamp ((m : ℝ) + 1)) _
      (abs_fineClamp_le hM)
    have hCy := fine_integral_tendsto μ hy (continuous_fineClamp ((m : ℝ) + 1)) _
      (abs_fineClamp_le hM)
    have hsum := (hA.add hB).add ((hCy.sub hCx).div_const ε)
    have hlt : (∫ t, fineTailFun m t ∂ν) + (∫ t, fineTailFun m t ∂ν) +
        ((∫ t, fineClamp ((m : ℝ) + 1) t ∂ν) - ∫ t, fineClamp ((m : ℝ) + 1) t ∂ν) / ε < η := by
      rw [sub_self, zero_div]
      linarith
    filter_upwards [hsum.eventually_lt_const hlt] with n hn
    refine lt_of_le_of_lt ?_ hn
    have h1 := fine_integrable (μ n) (hx.forall_aemeasurable n) (continuous_fineTailFun m) 1
      (abs_fineTailFun_le m)
    have h2 := fine_integrable (μ n) (hy.forall_aemeasurable n) (continuous_fineTailFun m) 1
      (abs_fineTailFun_le m)
    have h3 := fine_integrable (μ n) (hy.forall_aemeasurable n)
      (continuous_fineClamp ((m : ℝ) + 1)) _ (abs_fineClamp_le hM)
    have h4 := fine_integrable (μ n) (hx.forall_aemeasurable n)
      (continuous_fineClamp ((m : ℝ) + 1)) _ (abs_fineClamp_le hM)
    have h12 : Integrable (fun ω => fineTailFun m (X n ω) + fineTailFun m (Y n ω)) (μ n) :=
      h1.add h2
    have h34 : Integrable
        (fun ω => fineClamp ((m : ℝ) + 1) (Y n ω) - fineClamp ((m : ℝ) + 1) (X n ω)) (μ n) :=
      h3.sub h4
    have h5 : Integrable
        (fun ω => (fineClamp ((m : ℝ) + 1) (Y n ω) - fineClamp ((m : ℝ) + 1) (X n ω)) / ε)
        (μ n) := h34.div_const ε
    have hint : Integrable (fun ω => fineTailFun m (X n ω) + fineTailFun m (Y n ω) +
        (fineClamp ((m : ℝ) + 1) (Y n ω) - fineClamp ((m : ℝ) + 1) (X n ω)) / ε) (μ n) :=
      h12.add h5
    have hnonneg : ∀ ω, 0 ≤ fineTailFun m (X n ω) + fineTailFun m (Y n ω) +
        (fineClamp ((m : ℝ) + 1) (Y n ω) - fineClamp ((m : ℝ) + 1) (X n ω)) / ε := by
      intro ω
      have := fineTailFun_nonneg m (X n ω)
      have := fineTailFun_nonneg m (Y n ω)
      have := div_nonneg (sub_nonneg.2 (fineClamp_mono ((m : ℝ) + 1) (hle n ω))) he.le
      linarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnonneg) hint 1
    rw [one_mul] at hmarkov
    have hsub : {ω | ε ≤ |Y n ω - X n ω|} ⊆
        {ω | 1 ≤ fineTailFun m (X n ω) + fineTailFun m (Y n ω) +
          (fineClamp ((m : ℝ) + 1) (Y n ω) - fineClamp ((m : ℝ) + 1) (X n ω)) / ε} :=
      fun ω hω => fine_ordered_pointwise he (hle n ω) hω
    have hval : ∫ ω, fineTailFun m (X n ω) + fineTailFun m (Y n ω) +
        (fineClamp ((m : ℝ) + 1) (Y n ω) - fineClamp ((m : ℝ) + 1) (X n ω)) / ε ∂μ n =
        (∫ ω, fineTailFun m (X n ω) ∂μ n) + (∫ ω, fineTailFun m (Y n ω) ∂μ n) +
          ((∫ ω, fineClamp ((m : ℝ) + 1) (Y n ω) ∂μ n) -
            ∫ ω, fineClamp ((m : ℝ) + 1) (X n ω) ∂μ n) / ε := by
      rw [integral_add h12 h5, integral_add h1 h2, integral_div, integral_sub h3 h4]
    rw [← hval]
    exact (measureReal_mono hsub).trans hmarkov
  have h := ENNReal.tendsto_ofReal hreal
  simpa [ofReal_measureReal] using h

end ParticleReview.Shrinking
