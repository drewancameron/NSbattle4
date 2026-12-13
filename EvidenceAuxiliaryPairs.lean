module

public import EvidenceCovarianceRegular
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.HasLaw

/-! # Independent auxiliary draws in the scalar C1 estimator

Work at fixed calibration. The point law is the prior for the initial term
and the fitted constrained prior for the innovation term. A separate product
space supplies the fresh simulation streams for each point.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.EvidenceAuxiliary
open EvidenceBounds
variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {d K J : ℕ}

private theorem lp {f : A → ℝ} (hf : BB f) (μ : Measure A) [IsFiniteMeasure μ] :
    MemLp f 2 μ := by
  obtain ⟨C,hC⟩ := hf.bound
  exact .of_bound hf.meas.aestronglyMeasurable C (ae_of_all _ hC)

private theorem var_eq {f : A → ℝ} (hf : BB f) (μ : Measure A) [IsProbabilityMeasure μ] :
    variance f μ = (∫ x, f x * f x ∂μ) - (∫ x, f x ∂μ) * ∫ x, f x ∂μ := by
  rw [variance_eq_sub (lp hf μ)]
  simp only [sq, Pi.mul_def]

/-- C1 (65) on the product law of the two independent draws. -/
theorem half_pair (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ} (hf : BB f) :
    (∫ p, (f p.1 - f p.2)^2 ∂μ.prod μ) / 2 = variance f μ := by
  have hi := (lp hf μ).integrable one_le_two
  have hs := (lp (hf.mul hf) μ).integrable one_le_two
  have h := (hf.comp (measurable_fst (β := A))).sub (hf.comp measurable_snd)
  rw [integral_prod _ (lp h _).integrable_sq]
  have he (x : A) : (∫ y, (f x - f y)^2 ∂μ) =
      f x * f x - 2 * f x * (∫ y, f y ∂μ) + ∫ y, f y * f y ∂μ := by
    simp only [sub_sq]
    simp only [sq]
    erw [integral_add ((integrable_const _).sub (hi.const_mul _)) hs,
      integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul]
    simp [integral_const_mul]
  simp only [he]
  erw [integral_add (hs.sub ((hi.const_mul _).mul_const _)) (integrable_const _),
    integral_sub hs ((hi.const_mul _).mul_const _), integral_mul_const, integral_const_mul,
    var_eq hf μ]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- In particular, no estimate of the constrained mean is required. -/
theorem half_pair_testCov (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    {f : Point d → ℝ} (hf : BB f) :
    (∫ p, (f p.1 - f p.2)^2 ∂μ.prod μ) / 2 =
      testCov (fun g => ∫ x, g x ∂μ) f f :=
  (half_pair μ hf).trans (var_eq hf μ)

/-- C1 (51), evaluated on independent streams. -/
def average (K : ℕ) (f : Ω → ℝ) (z : Fin K → Ω) := (∑ i, f (z i)) / (K : ℝ)

theorem average_moments (ν : Measure Ω) [IsProbabilityMeasure ν] (hK : 0 < K)
    {f : Ω → ℝ} (hf : BB f) :
    (∫ z, average K f z ∂Measure.pi (fun _ : Fin K => ν)) = (∫ z, f z ∂ν) ∧
    variance (average K f) (Measure.pi fun _ : Fin K => ν) = (K : ℝ)⁻¹ * variance f ν := by
  let ρ := Measure.pi fun _ : Fin K => ν
  let F (i : Fin K) (z : Fin K → Ω) := f (z i)
  have he (i : Fin K) : HasLaw (Function.eval i) ν ρ :=
    (measurePreserving_eval (fun _ : Fin K => ν) i).hasLaw
  have hk : (K : ℝ) ≠ 0 := by positivity
  constructor
  · have h (i : Fin K) : (∫ z, F i z ∂ρ) = ∫ z, f z ∂ν :=
      (he i).integral_comp hf.meas.aestronglyMeasurable
    change (∫ z, (∑ i, F i z) / (K : ℝ) ∂ρ) = _
    rw [integral_div, integral_finsetSum _ (f := F) (fun i _ => ((he i).memLp_comp
      (lp hf ν)).integrable one_le_two)]
    simp [h, nsmul_eq_mul, hk]
  · have h : variance (∑ i, F i) ρ = ∑ _ : Fin K, variance f ν :=
      variance_sum_pi (μ := fun _ : Fin K => ν) (X := fun _ => f) (fun _ => lp hf ν)
    have heq : average K f = fun z => (∑ i, F i) z * (K : ℝ)⁻¹ := by
      funext z
      simp [average, F, div_eq_mul_inv]
    rw [heq, variance_mul_const, h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

private theorem total (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {W : A × Ω → ℝ} (h : BB W) :
    variance W (μ.prod ν) = variance (fun x => ∫ z, W (x,z) ∂ν) μ +
      ∫ x, variance (fun z => W (x,z)) ν ∂μ := by
  have hs (x : A) : BB (fun z => W (x,z)) := h.comp (measurable_const.prodMk measurable_id)
  have hi := h.integral ν
  simp only [var_eq h _, var_eq hi _, var_eq (hs _) ν]
  rw [integral_prod _ ((lp (h.mul h) _).integrable one_le_two),
    integral_prod _ ((lp h _).integrable one_le_two),
    integral_sub ((lp ((h.mul h).integral ν) μ).integrable one_le_two)
      ((lp (hi.mul hi) μ).integrable one_le_two)]
  ring

/-- The noisy response uses one outer point and K independent inner streams. -/
def noisy (K : ℕ) (W : A × Ω → ℝ) (p : A × (Fin K → Ω)) :=
  average K (fun z => W (p.1,z)) p.2

theorem noisy_bb (K : ℕ) {W : A × Ω → ℝ} (h : BB W) : BB (noisy K W) := by
  have hk (i : Fin K) : BB (fun p : A × (Fin K → Ω) => W (p.1,p.2 i)) :=
    h.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨(Finset.measurable_sum _ (fun i _ => (hk i).meas)).div_const _,
    (∑ _ : Fin K, C) / (K : ℝ), fun p => ?_⟩
  rw [noisy, average, abs_div, show |(K : ℝ)| = (K : ℝ) from abs_of_nonneg (Nat.cast_nonneg K)]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun _ _ => hC _))) (by positivity)

/-- C1 (63–66). At fixed calibration this applies to the initial prior and to
every constrained point law. The second term is the exact within-point bias. -/
theorem noisy_variance (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hK : 0 < K)
    {W : Point d × Ω → ℝ} (h : BB W) :
    variance (noisy K W) (μ.prod (Measure.pi fun _ : Fin K => ν)) =
      testCov (fun g => ∫ x, g x ∂μ) (fun x => ∫ z, W (x,z) ∂ν) (fun x => ∫ z, W (x,z) ∂ν)
      + (K : ℝ)⁻¹ * ∫ x, variance (fun z => W (x,z)) ν ∂μ := by
  have hs (x : Point d) : BB (fun z => W (x,z)) :=
    h.comp (measurable_const.prodMk measurable_id)
  have ha (x : Point d) := average_moments ν hK (hs x)
  rw [total μ _ (noisy_bb K h)]
  simp only [noisy, (ha _).1, (ha _).2, integral_const_mul]
  rw [var_eq (h.integral ν) μ]
  rfl

/-- C1 (65–66), before integrating over the uniform innovation time. -/
theorem noisy_pair (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hK : 0 < K)
    {W : Point d × Ω → ℝ} (h : BB W) :
    let ρ := μ.prod (Measure.pi fun _ : Fin K => ν)
    (∫ p, (noisy K W p.1 - noisy K W p.2)^2 ∂ρ.prod ρ) / 2 =
      testCov (fun g => ∫ x, g x ∂μ) (fun x => ∫ z, W (x,z) ∂ν) (fun x => ∫ z, W (x,z) ∂ν)
      + (K : ℝ)⁻¹ * ∫ x, variance (fun z => W (x,z)) ν ∂μ :=
  (half_pair _ (noisy_bb K h)).trans (noisy_variance μ ν hK h)

/-- Scalar C1 (52), with the Bessel correction. -/
def sampleVariance (N : ℕ) (f : A → ℝ) (p : Fin N → A) :=
  (∑ i, (f (p i) - average N f p)^2) / ((N : ℝ) - 1)

theorem sampleVariance_unbiased {N : ℕ} (hN : 1 < N)
    (μ : Measure A) [IsProbabilityMeasure μ] {f : A → ℝ} (hf : BB f) :
    (∫ p, sampleVariance N f p ∂Measure.pi (fun _ : Fin N => μ)) = variance f μ := by
  have hn : 0 < N := by omega
  have hn' : (1:ℝ) < N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by positivity
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  let ρ := Measure.pi fun _ : Fin N => μ
  have he (i : Fin N) : HasLaw (Function.eval i) μ ρ :=
    (measurePreserving_eval (fun _ : Fin N => μ) i).hasLaw
  have hi (i : Fin N) : MemLp (fun p : Fin N → A => f (p i)) 2 ρ :=
    (he i).memLp_comp (lp hf μ)
  have ha : MemLp (average N f) 2 ρ := by
    unfold average
    simp only [div_eq_mul_inv]
    exact (memLp_finsetSum _ fun i _ => hi i).mul_const _
  have hsum (p : Fin N → A) : (∑ i, (f (p i) - average N f p)^2) =
      (∑ i, f (p i)^2) - N * (average N f p)^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      average]
    field_simp
    ring
  have hs (i : Fin N) : (∫ p, f (p i)^2 ∂ρ) = ∫ x, f x^2 ∂μ :=
    (he i).integral_comp (hf.meas.pow_const 2).aestronglyMeasurable
  have hm := average_moments μ hn hf
  have hvar := hm.2
  rw [variance_eq_sub ha, hm.1] at hvar
  simp only [Pi.pow_apply, ρ] at hvar
  have hvar' := variance_eq_sub (lp hf μ)
  simp only [Pi.pow_apply] at hvar'
  simp only [sampleVariance, hsum, integral_div]
  rw [integral_sub (integrable_finsetSum _ fun i _ => (hi i).integrable_sq)
    (ha.integrable_sq.const_mul _), integral_const_mul,
    integral_finsetSum _ fun i _ => (hi i).integrable_sq]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_eq_iff hn1, eq_add_of_sub_eq hvar, hvar']
  field_simp
  ring

/-- C1 (64), including the additional variance of the noisy evaluations. -/
theorem initial_noisy {N : ℕ} (hN : 1 < N)
    (μ : Measure (Point d)) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hK : 0 < K)
    {W : Point d × Ω → ℝ} (h : BB W) :
    let ρ := μ.prod (Measure.pi fun _ : Fin K => ν)
    (∫ p, sampleVariance N (noisy K W) p ∂Measure.pi (fun _ : Fin N => ρ)) =
      testCov (fun g => ∫ x, g x ∂μ) (fun x => ∫ z, W (x,z) ∂ν) (fun x => ∫ z, W (x,z) ∂ν)
      + (K : ℝ)⁻¹ * ∫ x, variance (fun z => W (x,z)) ν ∂μ :=
  (sampleVariance_unbiased hN _ (noisy_bb K h)).trans (noisy_variance μ ν hK h)

/-- For positive H, a uniform time in (0,H) followed by two independent draws
from the same point kernel. At H = 0 this is the zero measure and the
innovation contribution is empty. -/
def pairLaw (H : ℝ) (κ : Kernel ℝ A) :=
  Measure.compProd (cond (volume : Measure ℝ) (Ioo 0 H)) (κ.prod κ)

/-- Scalar innovation part of C1 (54). -/
def innovation (H : ℝ) (J : ℕ) (R : ℝ × A → ℝ) (p : Fin J → ℝ × A × A) :=
  H / (2 * J) * ∑ j, (R ((p j).1,(p j).2.1) - R ((p j).1,(p j).2.2))^2

omit [MeasurableSpace A] in
theorem innovation_nonneg {H : ℝ} (hH : 0 ≤ H) (R : ℝ × A → ℝ)
    (p : Fin J → ℝ × A × A) : 0 ≤ innovation H J R p := by
  unfold innovation
  positivity

/-- Uniform-time C1 (54–65), valid also at the zero horizon since both
the statistic and the integral vanish there. -/
theorem innovation_mean {H : ℝ} (hH : 0 ≤ H) (hJ : 0 < J)
    (κ : Kernel ℝ A) [IsMarkovKernel κ] {R : ℝ × A → ℝ} (h : BB R) :
    (∫ p, innovation H J R p ∂Measure.pi (fun _ : Fin J => pairLaw H κ)) =
      ∫ s in Ioo 0 H, variance (fun x => R (s,x)) (κ s) := by
  rcases hH.eq_or_lt with h0 | hp
  · subst H
    simp [innovation]
  have ht : IsProbabilityMeasure (cond (volume : Measure ℝ) (Ioo 0 H)) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ioo, hp])
      (by simp [Real.volume_Ioo])
  have hi : IsProbabilityMeasure (pairLaw H κ) := by unfold pairLaw; infer_instance
  let D (p : ℝ × A × A) := (R (p.1,p.2.1) - R (p.1,p.2.2))^2
  have hd : BB D := by
    have hu : BB (fun p : ℝ × A × A => R (p.1,p.2.1) - R (p.1,p.2.2)) :=
      (h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        (h.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    simpa only [D, sq] using hu.mul hu
  have hm := (average_moments (pairLaw H κ) hJ hd).1
  have he : innovation H J R = fun p => H / 2 * average J D p := by
    funext p
    unfold innovation average D
    ring
  rw [he, integral_const_mul, hm]
  have hint := (lp hd (pairLaw H κ)).integrable one_le_two
  unfold pairLaw at hint ⊢
  rw [Measure.integral_compProd hint]
  simp only [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioo, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le, smul_eq_mul, Kernel.prod_apply]
  rw [← mul_assoc, show H / 2 * H⁻¹ = 1/2 by field_simp, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp only [one_div, inv_mul_eq_div]
  exact half_pair (κ s) (h.comp (measurable_const.prodMk measurable_id))

private theorem kernel_bb (κ : Kernel ℝ A) [IsMarkovKernel κ] {R : ℝ × A → ℝ}
    (h : BB R) : BB (fun s => ∫ x, R (s,x) ∂κ s) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨h.meas.stronglyMeasurable.integral_kernel_prod_right'.measurable, C, fun s => ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := κ s) (f := fun x => R (s,x))
    (C := C) (ae_of_all _ fun x => hC (s,x))

/-- The innovation samples include independent inner streams on both sides. -/
def simulated (K : ℕ) (W : (ℝ × Point d) × Ω → ℝ)
    (p : ℝ × Point d × (Fin K → Ω)) := noisy K W ((p.1,p.2.1),p.2.2)

/-- C1 (66), for an arbitrary fitted constrained-prior kernel. -/
theorem innovation_noisy {H : ℝ} (hH : 0 ≤ H) (hJ : 0 < J)
    (κ : Kernel ℝ (Point d)) [IsMarkovKernel κ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hK : 0 < K)
    {W : (ℝ × Point d) × Ω → ℝ} (h : BB W) :
    let β := κ.prod (Kernel.const ℝ (Measure.pi fun _ : Fin K => ν))
    (∫ p, innovation H J (simulated K W) p ∂Measure.pi (fun _ : Fin J => pairLaw H β)) =
      (∫ s in Ioo 0 H, testCov (fun g => ∫ x, g x ∂κ s)
        (fun x => ∫ z, W ((s,x),z) ∂ν) (fun x => ∫ z, W ((s,x),z) ∂ν)) +
      (K : ℝ)⁻¹ * ∫ s in Ioo 0 H, ∫ x, variance (fun z => W ((s,x),z)) ν ∂κ s := by
  intro β
  have hr : BB (simulated K W) := (noisy_bb K h).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have ha := h.integral ν
  have hb := kernel_bb κ ha
  have hc := (kernel_bb κ (ha.mul ha)).sub (hb.mul hb)
  have hg : BB (fun p : ℝ × Point d => variance (fun z => W (p,z)) ν) := by
    have hw (p : ℝ × Point d) : BB (fun z => W (p,z)) :=
      h.comp (measurable_const.prodMk measurable_id)
    simp only [var_eq (hw _) ν]
    exact ((h.mul h).integral ν).sub (ha.mul ha)
  let μ := volume.restrict (Ioo (0:ℝ) H)
  have : IsFiniteMeasure μ := by constructor; simp [μ, Real.volume_Ioo]
  rw [innovation_mean hH hJ β hr, ← integral_const_mul]
  erw [← integral_add ((lp hc μ).integrable one_le_two)
    (((lp (kernel_bb κ hg) μ).integrable one_le_two).const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp only [β, Kernel.prod_apply, Kernel.const_apply]
  exact noisy_variance (κ s) ν hK (W := fun p => W ((s,p.1),p.2))
    (h.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))

/-- C1 (67). The sum of the initial and innovation corrections is nonnegative,
with an explicit bound from the single-draw envelope in (49). -/
theorem inner_bias_bounds {H : ℝ} (hH : 0 ≤ H) (K : ℕ)
    (π : Measure (Point d)) [IsProbabilityMeasure π]
    (κ : Kernel ℝ (Point d)) [IsMarkovKernel κ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {W : (ℝ × Point d) × Ω → ℝ} (hm : Measurable W)
    {B : ℝ} (hb : ∀ y, |W y| ≤ B) :
    let Γ (s : ℝ) (x : Point d) := variance (fun z => W ((s,x),z)) ν
    (K : ℝ)⁻¹ * ((∫ x, Γ 0 x ∂π) + ∫ s in Ioo 0 H, ∫ x, Γ s x ∂κ s) ∈
      Icc 0 ((1 + H) * B^2 / K) := by
  intro Γ
  have h0 (s : ℝ) (x : Point d) : 0 ≤ Γ s x := variance_nonneg _ _
  have hu (s : ℝ) (x : Point d) : Γ s x ≤ B^2 := by
    have hw : BB (fun z => W ((s,x),z)) :=
      (show BB W from ⟨hm,B,hb⟩).comp (measurable_const.prodMk measurable_id)
    rw [show Γ s x = _ from var_eq hw ν]
    refine (sub_le_self _ (mul_self_nonneg _)).trans ?_
    simpa using integral_mono_of_nonneg (μ := ν)
      (f := fun z => W ((s,x),z) * W ((s,x),z))
      (ae_of_all _ fun z => mul_self_nonneg _) (integrable_const (B^2))
      (ae_of_all _ fun z => by
        simpa only [← sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb ((s,x),z)) 2)
  have hu' (s : ℝ) (μ : Measure (Point d)) [IsProbabilityMeasure μ] :
      (∫ x, Γ s x ∂μ) ≤ B^2 := by
    simpa using integral_mono_of_nonneg (μ := μ) (f := Γ s) (ae_of_all _ (h0 s))
      (integrable_const (B^2)) (ae_of_all _ (hu s))
  have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) H)) := by constructor; simp [Real.volume_Ioo]
  have ht : (∫ s in Ioo 0 H, ∫ x, Γ s x ∂κ s) ≤ H * B^2 := by
    simpa [Measure.real, Real.volume_Ioo, hH, smul_eq_mul] using
      integral_mono_of_nonneg (μ := volume.restrict (Ioo (0:ℝ) H))
        (f := fun s => ∫ x, Γ s x ∂κ s)
        (ae_of_all _ fun s => integral_nonneg (h0 s)) (integrable_const (B^2))
        (ae_of_all _ fun s => hu' s (κ s))
  constructor
  · exact mul_nonneg (by positivity) (add_nonneg (integral_nonneg (h0 0))
      (integral_nonneg (fun s => integral_nonneg (h0 s))))
  · rw [div_eq_inv_mul, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hu' 0 π) ht) (by positivity)

end NestedSampling.EvidenceAuxiliary
