module

public import ParticleSectionResponse

/-! # Covariance along a finite family of response curves

At each nonnegative time the restricted prior, multiplied by the reciprocal
cut radius, is a probability measure. Its covariance gives the integrand.
Polarisation of the continuous variance makes each cross term continuous
before exchanging the integral with the two finite sums.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp)
namespace ParticleReview.Growing

variable {X : Type} [MeasurableSpace X] {π : Measure X}
    {z : X → ℝ} {H : ℝ} {p : ℕ}

def sectionCovAt (π : Measure X) (z f g : X → ℝ) (s : ℝ) :=
  exp s * (∫ x in {x | z x < exp (-s)}, f x * g x ∂π) -
    (exp s * ∫ x in {x | z x < exp (-s)}, f x ∂π) *
    (exp s * ∫ x in {x | z x < exp (-s)}, g x ∂π)

/-- The initial covariance and the accumulated strict-prior covariance. -/
def sectionCurveCov (π : Measure X) (z : X → ℝ) (H : ℝ) (G F : ℝ → X → ℝ) :=
  covariance (G 0) (F 0) π + ∫ s in (0:ℝ)..H, sectionCovAt π z (G s) (F s) s

theorem sectionCurveCov_comm (π : Measure X) (z : X → ℝ) (H : ℝ) (G F : ℝ → X → ℝ) :
    sectionCurveCov π z H G F = sectionCurveCov π z H F G := by
  have he (s : ℝ) : sectionCovAt π z (G s) (F s) s = sectionCovAt π z (F s) (G s) s := by
    unfold sectionCovAt
    simp_rw [mul_comm (G s _) (F s _)]
    rw [mul_comm (exp s * ∫ x in {x | z x < exp (-s)}, G s x ∂π)]
  unfold sectionCurveCov
  rw [covariance_comm]
  simp_rw [he]

theorem sectionCurveCov_self (π : Measure X) (z : X → ℝ) (H : ℝ) (G : ℝ → X → ℝ)
    (hG : Measurable (G 0)) :
    sectionCurveCov π z H G G = variance (G 0) π + curveVariance π z H G := by
  simp only [sectionCurveCov,covariance_self hG.aemeasurable,curveVariance,
    sectionCovAt,sectionVarAt,sq]

private def strictLaw (π : Measure X) (z : X → ℝ) (s : ℝ) :=
  ENNReal.ofReal (exp s) • π.restrict {x | z x < exp (-s)}

private theorem strict_probability (hz : Measurable z) (hu : π.map z = unitDraw)
    {s : ℝ} (hs : 0 ≤ s) : IsProbabilityMeasure (strictLaw π z s) := by
  have hv : π {x | z x < exp (-s)} = ENNReal.ofReal (exp (-s)) := by
    change π (z ⁻¹' Iio (exp (-s))) = _
    rw [← Measure.map_apply hz measurableSet_Iio,hu]
    exact Mix.coin_true ⟨_,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  constructor
  rw [strictLaw,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,hv,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    ENNReal.ofReal_one]

private theorem strict_cov {s : ℝ} [IsProbabilityMeasure (strictLaw π z s)] {f g : X → ℝ}
    (hf : MemLp f 2 (strictLaw π z s)) (hg : MemLp g 2 (strictLaw π z s)) :
    sectionCovAt π z f g s = covariance f g (strictLaw π z s) := by
  rw [covariance_eq_sub hf hg]
  simp only [sectionCovAt,strictLaw,Pi.mul_apply,integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

private theorem strict_var {s : ℝ} [IsProbabilityMeasure (strictLaw π z s)] {f : X → ℝ}
    (hf : MemLp f 2 (strictLaw π z s)) :
    sectionVarAt π z f s = variance f (strictLaw π z s) := by
  rw [variance_eq_sub hf]
  simp only [sectionVarAt,strictLaw,Pi.pow_apply,integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

private theorem variance_sum {ρ : Measure X} [IsProbabilityMeasure ρ] {f : Fin p → X → ℝ}
    (hf : ∀ i, MemLp (f i) 2 ρ) (a : Fin p → ℝ) :
    variance (fun x => ∑ i, a i * f i x) ρ =
      ∑ i, ∑ j, a i * a j * covariance (f i) (f j) ρ := by
  have hm (i) : MemLp (fun x => a i * f i x) 2 ρ := (hf i).const_mul _
  rw [← covariance_self (memLp_finsetSum Finset.univ (fun i _ => hm i)).aemeasurable,
    covariance_fun_sum_fun_sum hm hm]
  simp only [covariance_const_mul_left,covariance_const_mul_right,mul_assoc,mul_left_comm]

variable [IsProbabilityMeasure π]

private theorem continuous_var (hz : Measurable z) (hu : π.map z = unitDraw)
    {G : ℝ → X → ℝ} (hg : ∀ t, Measurable (G t)) (hb : ∃ C : ℝ, ∀ t x, |G t x| ≤ C)
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t x, |G s x - G t x| ≤ K * |s-t|) :
    ContinuousOn (fun s => sectionVarAt π z (G s) s) (Ici 0) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨K,hK,hl⟩ := hl
  let c := max C 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right ..)
  let g (s : ℝ) (x : X) := G s x / c
  have hm (s : ℝ) : Measurable (g s) := (hg s).div_const c
  have hb' (s : ℝ) (x : X) : |g s x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos hc,div_le_one hc]
    exact (hC s x).trans (le_max_left ..)
  have hl' (s t : ℝ) (x : X) : |g s x - g t x| ≤ K / c * |s-t| := by
    unfold g
    rw [← sub_div,abs_div,abs_of_pos hc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hl s t x) hc.le
  have he (s : ℝ) : sectionVarAt π z (G s) s = c^2 * sectionVarAt π z (g s) s := by
    have he' : G s = (fun x => c * g s x) := funext fun x => (mul_div_cancel₀ _ hc.ne').symm
    rw [he']
    unfold sectionVarAt
    simp only [mul_pow]
    rw [integral_const_mul,integral_const_mul]
    ring
  simp_rw [he]
  exact continuousOn_const.mul (curveVar_continuous hz hu hm hb' (div_nonneg hK hc.le) hl')

private theorem continuous_cov (hz : Measurable z) (hu : π.map z = unitDraw)
    {G F : ℝ → X → ℝ} (hg : ∀ t, Measurable (G t)) (hf : ∀ t, Measurable (F t))
    (bg : ∃ C : ℝ, ∀ t x, |G t x| ≤ C) (bf : ∃ C : ℝ, ∀ t x, |F t x| ≤ C)
    (lg : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t x, |G s x - G t x| ≤ K * |s-t|)
    (lf : ∃ K : ℝ, 0 ≤ K ∧ ∀ s t x, |F s x - F t x| ≤ K * |s-t|) :
    ContinuousOn (fun s => sectionCovAt π z (G s) (F s) s) (Ici 0) := by
  have h1 := continuous_var hz hu hg bg lg
  have h2 := continuous_var hz hu hf bf lf
  obtain ⟨C,hC⟩ := bg
  obtain ⟨D,hD⟩ := bf
  obtain ⟨K,hK,lk⟩ := lg
  obtain ⟨L,hL,ll⟩ := lf
  have h3 := continuous_var hz hu (G := fun s => G s + F s) (fun s => (hg s).add (hf s))
    ⟨C+D,fun s x => (abs_add_le ..).trans (add_le_add (hC s x) (hD s x))⟩
    ⟨K+L,add_nonneg hK hL,fun s t x => by
      rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
      exact (abs_add_le ..).trans (add_le_add (lk s t x) (ll s t x))⟩
  refine ((((h3.sub h1).sub h2).div_const (2:ℝ))).congr ?_
  intro s hs
  let := strict_probability hz hu (show 0 ≤ s from hs)
  have hG : MemLp (G s) 2 (strictLaw π z s) :=
    .of_bound (hg s).aestronglyMeasurable C (ae_of_all _ (hC s))
  have hF : MemLp (F s) 2 (strictLaw π z s) :=
    .of_bound (hf s).aestronglyMeasurable D (ae_of_all _ (hD s))
  simp only [Pi.sub_apply]
  rw [strict_cov hG hF,strict_var hG,strict_var hF,strict_var (hG.add hF),variance_add hG hF]
  ring

omit [IsProbabilityMeasure π] in
private theorem strict_sum (hz : Measurable z) (hu : π.map z = unitDraw)
    {s : ℝ} (hs : 0 ≤ s) {f : Fin p → X → ℝ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) (a : Fin p → ℝ) :
    sectionVarAt π z (fun x => ∑ i, a i * f i x) s =
      ∑ i, ∑ j, a i * a j * sectionCovAt π z (f i) (f j) s := by
  let := strict_probability hz hu hs
  have hm (i) : MemLp (f i) 2 (strictLaw π z s) := by
    obtain ⟨C,hC⟩ := hb i
    exact .of_bound (hf i).aestronglyMeasurable C (ae_of_all _ hC)
  have hs' : MemLp (fun x => ∑ i, a i * f i x) 2 (strictLaw π z s) :=
    memLp_finsetSum Finset.univ (fun i _ => (hm i).const_mul (a i))
  rw [strict_var hs',variance_sum hm]
  simp_rw [strict_cov (hm _) (hm _)]

/-- Every linear combination uses the same matrix, with a covariance
contribution from the initial sample and from each strict prior. -/
theorem sectionCurveCov_sum (hz : Measurable z) (hu : π.map z = unitDraw) (hH : 0 ≤ H)
    (G : Fin p → ℝ → X → ℝ) (hg : ∀ i t, Measurable (G i t))
    (hb : ∀ i, ∃ C : ℝ, ∀ t x, |G i t x| ≤ C)
    (hl : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ s t x, |G i s x - G i t x| ≤ K * |s-t|)
    (a : Fin p → ℝ) :
    variance (fun x => ∑ i, a i * G i 0 x) π +
      curveVariance π z H (fun s x => ∑ i, a i * G i s x) =
      ∑ i, ∑ j, a i * a j * sectionCurveCov π z H (G i) (G j) := by
  let R (i j : Fin p) (s : ℝ) := a i * a j * sectionCovAt π z (G i s) (G j s) s
  have hR (i j) : IntervalIntegrable (R i j) volume 0 H := by
    have hc := continuous_cov hz hu (hg i) (hg j) (hb i) (hb j) (hl i) (hl j)
    exact (ContinuousOn.intervalIntegrable_of_Icc hH
      (hc.mono fun _ hs => hs.1)).const_mul _
  have hS (i) : IntervalIntegrable (fun s => ∑ j, R i j s) volume 0 H := by
    simpa only [← Finset.sum_apply] using
      IntervalIntegrable.sum Finset.univ (fun j _ => hR i j)
  have he : curveVariance π z H (fun s x => ∑ i, a i * G i s x) =
      ∫ s in (0:ℝ)..H, ∑ i, ∑ j, R i j s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hH] at hs
    exact strict_sum hz hu hs.1 (fun i => hg i s)
      (fun i => by obtain ⟨C,hC⟩ := hb i; exact ⟨C,hC s⟩) a
  have hm (i) : MemLp (G i 0) 2 π := by
    obtain ⟨C,hC⟩ := hb i
    exact .of_bound (hg i 0).aestronglyMeasurable C (ae_of_all _ (hC 0))
  rw [variance_sum hm,he,intervalIntegral.integral_finsetSum (fun i _ => hS i)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _ => hR _ j)]
  simp only [R,intervalIntegral.integral_const_mul,sectionCurveCov,mul_add,
    Finset.sum_add_distrib]

end ParticleReview.Growing
