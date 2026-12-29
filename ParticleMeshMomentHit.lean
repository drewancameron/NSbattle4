module

public import ParticleMeshTimeLaw
public import ParticleMeshCharApprox
import InitialObservationCLT
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Joint weak convergence of the strict-hit rank moment and evidence

The two coordinates are encoded as a complex number only to apply the
real inner product form of Lévy's theorem. The limit is the ordinary
product measure on pairs. Transferring to the random event changes only
the first coordinate, including when several live labels have equal rank. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ p : ℝ}

private theorem mesh_pair_char {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A E : Ω → ℝ} (ha : Measurable A) (he : Measurable E) (z : ℂ) :
    charFun (P.map (fun ω => Complex.equivRealProdCLM.symm (A ω,E ω))) z =
      ∫ ω, meshPhase z.re (A ω) * meshPhase z.im (E ω) ∂P := by
  have hm : Measurable (fun ω => Complex.equivRealProdCLM.symm (A ω,E ω)) :=
    Complex.equivRealProdCLM.symm.continuous.measurable.comp (ha.prodMk he)
  rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  simp only [meshPhase]
  rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  simp [Complex.inner,Complex.equivRealProdCLM_symm_apply]

private theorem mesh_pair_limit {A E : ∀ n, Noise M.toSamplerData n → ℝ}
    (ha : ∀ n, Measurable (A n)) (he : ∀ n, Measurable (E n)) (μ : ProbabilityMeasure ℝ)
    (hjoint : ∀ r s : ℝ, Tendsto (fun n => ∫ ω,
      meshPhase r (A n ω) * meshPhase s (E n ω) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (charFun (μ : Measure ℝ) r * (Real.exp (-(s^2/2) * lateVariance M) : ℂ)))) :
    TendstoInDistribution (fun n ω => (A n ω,E n ω)) atTop id (runLaw M.toSamplerData)
      ((μ : Measure ℝ).prod (gaussianReal 0 (lateVariance M).toNNReal)) := by
  let e := Complex.equivRealProdCLM
  let P := (μ : Measure ℝ).prod (gaussianReal 0 (lateVariance M).toNNReal)
  have h : TendstoInDistribution (fun n ω => e.symm (A n ω,E n ω)) atTop
      (fun y : ℝ × ℝ => e.symm (y.1,y.2)) (runLaw M.toSamplerData) P := by
    apply TendstoInDistribution.of_tendsto_charFun
      (fun n => (e.symm.continuous.measurable.comp ((ha n).prodMk (he n))).aemeasurable)
      e.symm.continuous.measurable.aemeasurable
    intro z
    change Tendsto (fun n => charFun ((runLaw M.toSamplerData n).map
      (fun ω => Complex.equivRealProdCLM.symm (A n ω,E n ω))) z) atTop
        (𝓝 (charFun (P.map (fun y => Complex.equivRealProdCLM.symm (y.1,y.2))) z))
    simp_rw [mesh_pair_char (ha _) (he _) z]
    rw [mesh_pair_char (P := P) (A := Prod.fst) (E := Prod.snd) measurable_fst measurable_snd z]
    unfold P
    rw [integral_prod_mul (meshPhase z.re) (meshPhase z.im)]
    have hφ (Q : Measure ℝ) (r : ℝ) : (∫ y, meshPhase r y ∂Q) = charFun Q r := by
      simp only [meshPhase,charFun_apply_real,Complex.ofReal_mul]
    rw [hφ,hφ,charFun_centered _ (lateVariance_pos M).le z.im]
    exact hjoint z.re z.im
  apply (h.continuous_comp e.continuous).congr
  · intro n
    exact ae_of_all _ fun _ => e.apply_symm_apply _
  · exact ae_of_all _ fun _ => e.apply_symm_apply _

private theorem mesh_pair_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A B E : ∀ n, Ω n → ℝ} {Q : Measure (ℝ × ℝ)} [IsProbabilityMeasure Q]
    (ha : ∀ n, Measurable (A n)) (hb : ∀ n, Measurable (B n)) (he : ∀ n, Measurable (E n))
    (h : TendstoInDistribution (fun n ω => (A n ω,E n ω)) atTop id P Q)
    (hc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {ω | ε ≤ |B n ω - A n ω|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => (B n ω,E n ω)) atTop id P Q := by
  apply tendstoInDistribution_of_row_perturbation h
    (fun n => (hb n).prodMk (he n)) (fun n => (ha n).prodMk (he n))
  intro ε hε
  simpa [Prod.norm_def,Real.norm_eq_abs] using hc ε hε

private theorem measurable_countable_eval {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → ℕ → ℝ) (hF : ∀ k, Measurable (fun ω => F ω k))
    {K : Ω → ℕ} (hK : Measurable K) : Measurable (fun ω => F ω (K ω)) :=
  (measurable_from_prod_countable_left (f := fun z : Ω × ℕ => F z.1 z.2) hF).comp
    (measurable_id.prodMk hK)

theorem meshMoment_stop_measurable (p : ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (fun ω => meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n))) :=
  measurable_countable_eval (meshMoment M p n) (meshMoment_measurable M p n)
    (measurable_stopIndex M.toSamplerData n (δ n))

theorem mesh_moment_hit_joint (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (hp : 0 < p) (μ : ProbabilityMeasure ℝ)
    (hjoint : ∀ r s : ℝ, Tendsto (fun n => ∫ ω,
      Complex.exp ((r * meshMoment M p n ω (meshIndex (ρ * M.evidence) n) : ℝ) *
        Complex.I) * Complex.exp ((s * (Real.sqrt (population n) *
          (normalizedRemainder M δ n ω - M.evidence)) : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (charFun (μ : Measure ℝ) r * (Real.exp (-(s^2/2) * lateVariance M) : ℂ)))) :
    TendstoInDistribution (fun n ω =>
      (meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)),
        Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))) atTop id
      (runLaw M.toSamplerData) ((μ : Measure ℝ).prod
        (gaussianReal 0 (lateVariance M).toNNReal)) := by
  let A := fun n ω => meshMoment M p n ω (meshIndex (ρ * M.evidence) n)
  let E := fun n ω => Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)
  have hA (n) : Measurable (A n) := meshMoment_measurable M _ n _
  have hE (n) : Measurable (E n) :=
    ((measurable_normalizedRemainder M δ n).sub_const _).const_mul _
  exact mesh_pair_transfer hA (meshMoment_stop_measurable M p δ) hE
    (mesh_pair_limit M hA hE μ hjoint) (meshMoment_hit M hδ hr hρ hp.le)

end ParticleReview.Shrinking
