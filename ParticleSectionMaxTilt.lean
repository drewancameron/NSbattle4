module

public import ParticleSectionMaxMix

/-! # Backward exponential tilt for historical records

The cost grows by 1 + rq per step in Lᵖ. Here r can be 2/(N-1)
and q is the conjugate exponent. No linearity of the envelope is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace ParticleReview.Pool

variable {p q r : ℝ} {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {ρ : Measure X} {ν : Measure W} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {B : ℝ}

private theorem tilt_pointwise (h : p.HolderConjugate q) (hr : 0 ≤ r)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + r*v)^p ≤ (1+r*q)^p *
      (1/(1+r*q) * u^p + (r*q/(1+r*q)) * (v^p/q^p)) := by
  have hq := h.symm.pos
  have ha : 0 < 1+r*q := by positivity
  have hc := (convexOn_rpow h.lt.le).2 (show u ∈ Ici (0:ℝ) from hu)
    (show v/q ∈ Ici (0:ℝ) from div_nonneg hv hq.le)
    (show 0 ≤ 1/(1+r*q) by positivity) (show 0 ≤ r*q/(1+r*q) by positivity)
    (by rw [← add_div,div_self ha.ne'])
  simp only [smul_eq_mul,div_rpow hv hq.le] at hc
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (rpow_nonneg ha.le p))
  rw [← mul_rpow ha.le (by positivity)]
  congr 1
  field_simp

theorem maxStep_tilt_lp (h : (ρ ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hp : p.HolderConjugate q) (hr : 0 ≤ r)
    (hz : Measurable z) (hf : Measurable f) (h0 : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, (f x + r * maxStep D Q z f x)^p ∂ρ) ≤ (1+r*q)^p * ∫ x, f x ^ p ∂ρ := by
  let M := maxStep D Q z f
  have hn : 0 ≤ M := maxStep_nonneg D Q z h0
  have hi := bounded_rpow_integrable ρ hp.pos.le hf h0 hb
  have hj : Integrable (fun x => M x ^ p) ρ :=
    bounded_rpow_integrable ρ hp.pos.le (measurable_maxStep D Q hz hf) hn
      (maxStep_bound D Q hz h0 hb)
  have hq := hp.symm.pos
  have ha : 0 < 1+r*q := by positivity
  have hb' := hi.const_mul (1/(1+r*q))
  have hc := (hj.div_const (q^p)).const_mul (r*q/(1+r*q))
  refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
    rpow_nonneg (add_nonneg (h0 x) (mul_nonneg hr (hn x))) p)
    ((hb'.add hc).const_mul ((1+r*q)^p)) (ae_of_all _ fun x =>
      tilt_pointwise hp hr (h0 x) (hn x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hb' hc, integral_const_mul,integral_const_mul,integral_div]
  have hu : (∫ x, M x^p ∂ρ)/q^p ≤ ∫ x, f x^p ∂ρ :=
    (div_le_iff₀ (by positivity : 0 < q^p)).mpr
      ((maxStep_lp h hp hz hf h0 hb).trans_eq (mul_comm _ _))
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ha.le p)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by positivity :
    0 ≤ r*q/(1+r*q)))).trans_eq (by rw [← add_mul,← add_div,div_self ha.ne',one_mul])

end ParticleReview.Pool
