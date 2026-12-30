module

public import ParticleSectionResponseAverage

/-! # Second moment of the integrated response error

Cauchy–Schwarz in time reduces the square of the accumulated error to
an integral of pointwise squares. Each time may use a different
exceptional set in the row law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Growing

variable {U : Type} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] {H : ℝ}

theorem response_square_integrable (hH : 0 ≤ H) (R : ℝ → U → ℝ)
    (hm : Measurable (Function.uncurry R)) {C : ℝ}
    (hb : ∀ s ∈ Ioc 0 H, ∀ x, |R s x| ≤ C) (hc : 0 ≤ C) :
    Integrable (fun x => (∫ s in Ioc 0 H, |R s x|)^2) μ := by
  have hm' : Measurable (fun x => ∫ s in Ioc 0 H, |R s x|) :=
    ((continuous_abs.measurable.comp hm).stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 H))).measurable
  refine Integrable.of_bound (hm'.pow_const 2).aestronglyMeasurable ((C * H)^2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (sq_le_sq₀ (integral_nonneg fun s => abs_nonneg _) (mul_nonneg hc hH)).mpr ?_
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 H)
    (f := fun s => |R s x|) (C := C) measure_Ioc_lt_top
    (fun s hs => by simpa only [Real.norm_eq_abs,abs_abs] using hb s hs x)
  rw [Real.volume_real_Ioc_of_le hH,sub_zero] at h
  exact (le_abs_self _).trans h

private theorem response_time_square (hH : 0 ≤ H) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ s ∈ Ioc 0 H, |g s| ≤ C) :
    (∫ s in Ioc 0 H, |g s|)^2 ≤ H * ∫ s in Ioc 0 H, |g s|^2 := by
  let ν := volume.restrict (Ioc 0 H)
  have hi : MemLp (fun s => |g s|) (ENNReal.ofReal 2) ν := by
    refine .of_bound (continuous_abs.measurable.comp hg).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs,abs_abs] using hb s hs
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all ν fun _ => zero_le_one) (ae_of_all ν fun s => abs_nonneg (g s))
    (memLp_const (1 : ℝ)) hi
  simp only [one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,ν,setIntegral_const,
    Real.volume_real_Ioc_of_le hH,sub_zero,smul_eq_mul,mul_one] at hcs
  refine (pow_le_pow_left₀ (integral_nonneg fun s => abs_nonneg _) hcs 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hH,Real.sq_sqrt (integral_nonneg fun s => sq_nonneg _)]

/-- Integrate the rare-event estimate for the square at each time.
No joint event over the continuum of times is needed. -/
theorem response_square_average (hH : 0 ≤ H) (R : ℝ → U → ℝ)
    (hm : Measurable (Function.uncurry R)) {C δ p : ℝ}
    (hb : ∀ s ∈ Ioc 0 H, ∀ x, |R s x| ≤ C)
    (hp : ∀ s ∈ Ioc 0 H, μ.real {x | δ ≤ |R s x|} ≤ p)
    (hd : 0 ≤ δ) (hc : 0 ≤ C) :
    (∫ x, (∫ s in Ioc 0 H, |R s x|)^2 ∂μ) ≤ H^2 * (δ^2 + C^2 * p) := by
  let G (s : ℝ) (x : U) := |R s x|^2
  have hGm : Measurable (Function.uncurry G) := (continuous_abs.measurable.comp hm).pow_const 2
  have hGb (s : ℝ) (hs : s ∈ Ioc 0 H) (x : U) : ‖G s x‖ ≤ C^2 := by
    unfold G
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (abs_nonneg _) hc).mpr (hb s hs x)
  have hG : Integrable (Function.uncurry G) ((volume.restrict (Ioc 0 H)).prod μ) := by
    refine Integrable.of_bound hGm.aestronglyMeasurable (C^2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with q hq
    exact hGb q.1 hq q.2
  have hpoint (s : ℝ) (hs : s ∈ Ioc 0 H) :
      (∫ x, G s x ∂μ) ≤ δ^2 + C^2 * p := by
    let A := {x | δ ≤ |R s x|}
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp hm.of_uncurry_left)
    have hi : Integrable (G s) μ := .of_bound hGm.of_uncurry_left.aestronglyMeasurable
      (C^2) (ae_of_all _ (hGb s hs))
    have hj := (integrable_const (μ := μ) (C^2)).indicator hA
    calc
      _ ≤ ∫ x, (δ^2 + A.indicator (fun _ => C^2) x) ∂μ := by
        refine integral_mono hi ((integrable_const _).add hj) (fun x => ?_)
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          exact ((le_abs_self _).trans (hGb s hs x)).trans (le_add_of_nonneg_left (sq_nonneg _))
        rw [indicator_of_notMem hx,add_zero]
        exact (sq_le_sq₀ (abs_nonneg _) hd).mpr (not_le.mp hx).le
      _ = δ^2 + C^2 * μ.real A := by
        rw [integral_add (integrable_const _) hj,integral_indicator_const _ hA]
        simp [mul_comm]
      _ ≤ δ^2 + C^2 * p := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hp s hs) (sq_nonneg _))
  refine (integral_mono (response_square_integrable μ hH R hm hb hc)
    (hG.integral_prod_right.const_mul H) (fun x =>
      response_time_square hH hm.of_uncurry_right (fun s hs => hb s hs x))).trans ?_
  simp only [Function.uncurry]
  rw [integral_const_mul,← integral_integral_swap hG,sq H,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hH
  refine (integral_mono_ae hG.integral_prod_left (integrable_const (δ^2 + C^2 * p))
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hpoint))).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hH,sub_zero,smul_eq_mul]

end ParticleReview.Growing
