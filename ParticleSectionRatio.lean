module

public import ParticleSectionLimit
import EvidenceAnchorVariance
import StoppingPath
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Posterior fluctuations from a single unnormalised contrast

The contrast and denominator use the same labelled row and the same
measurable index. A zero denominator is allowed on finite rows. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L u : X → ℝ} {F : ℝ → X → Ω → X} {V : ℝ}

def sectionPosteriorMean (π : Measure X) (L u : X → ℝ) :=
  (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)

def sectionContrast (π : Measure X) (L u : X → ℝ) (x : X) :=
  L x * (u x - sectionPosteriorMean π L u)

def sectionPosteriorReport (π : Measure X) (z : X → ℝ) (F : ℝ → X → Ω → X)
    (L u : X → ℝ) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n) :=
  Real.sqrt (population n) * (History.posterior z L u n j (directHistory z F n ζ) -
    sectionPosteriorMean π L u)

theorem sectionContrast_integral (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) (hp : 0 < ∫ x, L x ∂π) :
    ∫ x, sectionContrast π L u x ∂π = 0 := by
  obtain ⟨B,hB⟩ := bL
  obtain ⟨U,hU⟩ := bu
  have hi : Integrable L π := .of_bound hL.aestronglyMeasurable B (ae_of_all _ hB)
  have hj : Integrable (fun x => L x * u x) π :=
    .of_bound (hL.mul hu).aestronglyMeasurable (B * U) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hB x) (hU x) (abs_nonneg _) ((abs_nonneg _).trans (hB x)))
  simp only [sectionContrast,mul_sub]
  rw [integral_sub hj (hi.mul_const _),integral_mul_const,sectionPosteriorMean,
    mul_div_cancel₀ _ hp.ne',sub_self]

omit [IsProbabilityMeasure π] in
theorem total_sectionContrast (π : Measure X) (z L u : X → ℝ) {n : ℕ} (j : ℕ)
    (P : History X n) :
    History.total z (sectionContrast π L u) n j P =
      History.total z (fun x => L x * u x) n j P -
        sectionPosteriorMean π L u * History.total z L n j P := by
  let b := sectionPosteriorMean π L u
  have he (x) : sectionContrast π L u x = L x * u x - b * L x := by
    unfold sectionContrast b
    ring
  have hw (i : ℕ) (x) : eventWeight n (i+1) * sectionContrast π L u x =
      eventWeight n (i+1) * (L x * u x) - b * (eventWeight n (i+1) * L x) := by
    rw [he]
    ring
  simp only [History.total,History.deadSum,History.liveMean,↓hw,he,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  unfold b
  ring

theorem measurable_sectionPosteriorReport (π : Measure X) (hz : Measurable z)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hL : Measurable L) (hu : Measurable u) {n : ℕ} {J : DirectNoise X Ω n → ℕ}
    (hm : Measurable J) :
    Measurable (fun ζ => sectionPosteriorReport π z F L u (J ζ) ζ) := by
  have ht : Measurable (fun ζ => History.posterior z L u n (J ζ) (directHistory z F n ζ)) :=
    (measurable_from_prod_countable_left
      (f := fun q : DirectNoise X Ω n × ℕ => History.posterior z L u n q.2
        (directHistory z F n q.1)) fun j => (History.measurable_posterior hz hL hu n j).comp
          (Pool.measurable_directHistory hz hF n)).comp (measurable_id.prodMk hm)
  exact (ht.sub_const _).const_mul _

private theorem gaussian_ratio {A D : ∀ n, DirectNoise X Ω n → ℝ} {d : ℝ}
    (hA : SectionGaussian π μ A V) (hd : 0 < d) (hm : ∀ n, Measurable (D n))
    (hD : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => directLaw π μ n
      {ζ | ε ≤ |D n ζ - d|}) atTop (𝓝 0)) :
    SectionGaussian π μ (fun n ζ => A n ζ * (D n ζ)⁻¹) (V / d^2) := by
  have hi := continuous_pair_row (directLaw π μ) (g := fun p => p.1⁻¹)
    (continuousAt_fst.inv₀ hd.ne') hD hD
  have h := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2)
    (by fun_prop) hA (fun n => (hm n).inv) hi
  have hs : (gaussianReal 0 V.toNNReal).map (· * d⁻¹) =
      gaussianReal 0 (V / d ^ 2).toNNReal := by
    rw [gaussianReal_map_mul_const,mul_zero,div_eq_mul_inv,mul_comm V,← inv_pow,
      Real.toNNReal_mul (sq_nonneg _)]
    congr 2
    exact Subtype.ext (Real.coe_toNNReal _ (sq_nonneg _)).symm
  refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Measure.map_id,id_eq,hs,Pi.inv_apply] using h.tendsto

/-- A Gaussian total for the unnormalised contrast gives the posterior
law at any common measurable index with a consistent denominator. -/
theorem section_ratio (hz : Measurable z)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) (hp : 0 < ∫ x, L x ∂π)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |History.total z L n (J n ζ) (directHistory z F n ζ) - ∫ x, L x ∂π|}) atTop (𝓝 0))
    (hc : SectionGaussian π μ
      (fun n ζ => sectionReport π z F (sectionContrast π L u) (J n ζ) ζ) V) :
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u (J n ζ) ζ)
      (V / (∫ x, L x ∂π)^2) := by
  let D (n : ℕ) (ζ : DirectNoise X Ω n) := History.total z L n (J n ζ) (directHistory z F n ζ)
  have hD (n) : Measurable (D n) := measurable_row_total hz hF hL (hm n)
  have hd' (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => directLaw π μ n
      {ζ | ε ≤ |D n ζ - ∫ x, L x ∂π|}) atTop (𝓝 0) := by
    simpa [ofReal_measureReal,D] using ENNReal.tendsto_ofReal (hd ε hε)
  have hC : Measurable (sectionContrast π L u) := hL.mul (hu.sub_const _)
  refine tendstoInDistribution_of_row_perturbation (gaussian_ratio hc hp hD hd')
    (fun n => measurable_sectionPosteriorReport π hz hF hL hu (hm n))
    (fun n => (((measurable_row_total hz hF hC (hm n)).sub_const _).const_mul _).mul
      (hD n).inv) ?_
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hd' _ hp) (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ζ hζ
  by_cases hn : D n ζ = 0
  · change (∫ x, L x ∂π) ≤ |D n ζ - ∫ x, L x ∂π|
    rw [hn,zero_sub,abs_neg,abs_of_pos hp]
  · unfold D at hn
    simp only [Set.mem_ofPred_eq,sectionPosteriorReport,History.posterior,ite_eq_right hn,
      sectionReport,sectionContrast_integral hL bL hu bu hp,sub_zero,total_sectionContrast,D] at hζ
    apply False.elim
    refine hε.not_ge (le_trans hζ ?_)
    apply le_of_eq
    rw [norm_eq_zero,sub_eq_zero]
    field_simp

end ParticleReview.Growing
