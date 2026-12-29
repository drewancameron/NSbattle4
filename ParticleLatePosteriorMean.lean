module

public import ParticleLatePosteriorEnvelope

/-! # Convergence in mean for a bounded-mark G3 fit

A high-probability estimate gives the small-error contribution. On
the exceptional set we split off the discounted score tail and apply a
second-moment bound at the end of a fixed initial horizon. The horizon
can then tend to infinity without any constraint on the event rule.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking

private theorem mean_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U E : Ω → ℝ} {V c r δ : ℝ}
    (hm : Measurable U) (hr : 0 < r) (hδ : 0 < δ)
    (hx : Integrable (fun ω => max (|U ω| - c * E ω) 0) μ)
    (he : Integrable (fun ω => E ω ^ 2) μ) :
    Integrable (fun ω => |U ω - V|) μ ∧
    (∫ ω, |U ω - V| ∂μ) ≤
      δ + (∫ ω, max (|U ω| - c * E ω) 0 ∂μ) +
        r * (∫ ω, E ω ^ 2 ∂μ) + μ.real {ω | δ ≤ |U ω - V|} * (c^2/r + |V|) := by
  let X := fun ω => max (|U ω| - c * E ω) 0
  let A := {ω | δ ≤ |U ω - V|}
  let D := c^2/r + |V|
  let Y := A.indicator (fun _ => D)
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub_const V))
  have hy : Integrable Y μ := (integrable_const D).indicator hA
  have hdom (ω) : |U ω - V| ≤ δ + X ω + r * E ω^2 + Y ω := by
    have hx' : 0 ≤ X ω := le_max_right ..
    by_cases ha : ω ∈ A
    · unfold Y
      rw [indicator_of_mem ha]
      have hq : c * E ω ≤ r * E ω^2 + c^2/r := by
        field_simp
        nlinarith only [sq_nonneg (r*E ω - c),sq_nonneg (r*E ω + c)]
      have hw : |U ω| - c * E ω ≤ X ω := le_max_left ..
      unfold D
      linarith only [hδ,hq,hw,abs_sub (U ω) V]
    · unfold Y
      rw [indicator_of_notMem ha,add_zero]
      exact (lt_of_not_ge ha).le.trans (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right hx') (mul_nonneg hr.le (sq_nonneg _)))
  have hg : Integrable (fun ω => δ + X ω + r * E ω^2 + Y ω) μ :=
    (((integrable_const δ).add hx).add (he.const_mul r)).add hy
  have hi : Integrable (fun ω => |U ω - V|) μ := hg.mono'
    (continuous_abs.measurable.comp (hm.sub_const V)).aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs,abs_abs]; exact hdom ω)
  refine ⟨hi,(integral_mono hi hg hdom).trans_eq ?_⟩
  have h1 : Integrable (fun ω => δ + X ω) μ := (integrable_const δ).add hx
  have h2 : Integrable (fun ω => δ + X ω + r * E ω ^ 2) μ := h1.add (he.const_mul r)
  unfold Y at *
  unfold X at *
  rw [integral_add h2 hy,integral_add h1 (he.const_mul r),
    integral_add (integrable_const δ) hx,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_indicator_const _ hA,smul_eq_mul]

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {B V : ℝ}
  {U : ∀ n, Noise M.toSamplerData n → ℝ}

/-- Absolute convergence in row L¹, with integrability explicit on
all sufficiently large rows. -/
structure G3MeanConsistency (M : Model d) (U : ∀ n, Noise M.toSamplerData n → ℝ)
    (V : ℝ) : Prop where
  integrable : ∀ᶠ n in atTop, Integrable (fun ω => |U n ω - V|) (runLaw M.toSamplerData n)
  mean : Tendsto (fun n => ∫ ω, |U n ω - V| ∂runLaw M.toSamplerData n) atTop (𝓝 0)

/-- The bound on the mark is uniform. Neither the mark nor the finite
event at which its variance is evaluated has to be deterministic. -/
theorem g3_variance_mean (h : PosteriorConsistent M U V)
    (hb : ∀ n ω, ∃ (f : Point d → ℝ) (k : ℕ), (∀ x, |f x| ≤ B) ∧
      |U n ω| ≤ lateCov S f f n ω k k) : G3MeanConsistency M U V := by
  have hu (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop,
      Integrable (fun ω => |U n ω - V|) (runLaw M.toSamplerData n) ∧
      (∫ ω, |U n ω - V| ∂runLaw M.toSamplerData n) < ε := by
    let δ := ε/4
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨l,hl⟩ := (((scoreTail_tendsto B 1).const_mul 2).eventually_lt_const
      (show 2*0 < δ by simpa)).exists
    simp only [scoreTail,div_one] at hl
    let C := exp (2*(l:ℝ)*(2^(2*2)-1))
    let r := δ/C
    have hC : 0 < C := exp_pos _
    have hr : 0 < r := div_pos hδ hC
    let c := 2*(4*B)^2
    have ht := (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp (h.tends δ hδ)
    rw [ENNReal.toReal_zero] at ht
    have hp := (ht.mul_const (c^2/r + |V|)).eventually_lt_const
      (show 0 * (c^2/r + |V|) < δ by simpa)
    filter_upwards [eventually_ge_atTop 15,hp] with n hn hbad
    obtain ⟨hx,hex⟩ := gram_excess_mean S hn l (h.meas n) (hb n)
    obtain ⟨he,hee⟩ := familyRecordCount_average_pow S (Nat.cast_nonneg (α := ℝ) l) 2 2 n
    obtain ⟨hi,hi'⟩ := mean_split (μ := runLaw M.toSamplerData n) (V := V)
      (E := familyEnvelope S l 2 n) (c := c) (h.meas n) hr hδ hx he
    refine ⟨hi,hi'.trans_lt ?_⟩
    have hq : r * (∫ ω, familyEnvelope S l 2 n ω ^ 2 ∂runLaw M.toSamplerData n) ≤ δ :=
      (mul_le_mul_of_nonneg_left hee hr.le).trans_eq (div_mul_cancel₀ _ hC.ne')
    have heq : δ + δ + δ + δ = ε := by unfold δ; ring
    exact (add_lt_add (add_lt_add_of_lt_of_le
      (add_lt_add_right (hex.trans_lt hl) _) hq) hbad).trans_eq heq
  refine ⟨(hu 1 one_pos).mono fun _ hn => hn.1,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [hu ε hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  exact hn.2

end ParticleReview.Shrinking
