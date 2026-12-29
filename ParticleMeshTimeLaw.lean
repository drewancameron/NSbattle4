module

public import ParticleMeshHitResult
public import ParticleMeshMomentTight
public import ParticleLateVarianceLimit
import InitialObservationCLT
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # From joint rank and remainder transforms to the strict-hit law

The limiting measure is a pushforward of the product of the rank moment
law and the Gaussian evidence law. Only the critical dimension uses the
second coordinate. Both coordinates on the sampling side use the same row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ} {ρ : ℝ}

def meshTimeProjection (x : Point d) (ρ : ℝ) (z : ℝ × ℝ) : ℝ :=
  meshPeakCoefficient M x * (z.1 - (ρ * M.evidence)^(peakExponent M) / (peakExponent M + 1)) +
    if (d:ℝ) = 4*M.b then z.2 / M.evidence else 0

theorem meshTimeProjection_continuous (x : Point d) (ρ : ℝ) :
    Continuous (meshTimeProjection M x ρ) := by
  unfold meshTimeProjection
  by_cases hd : (d:ℝ) = 4*M.b <;> simp only [hd,↓reduceIte] <;> fun_prop

def meshTimeLaw (x : Point d) (ρ : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨((μ : Measure ℝ).prod (gaussianReal 0 (lateVariance M).toNNReal)).map
    (meshTimeProjection M x ρ), (Measure.isProbabilityMeasure_map_iff
      (meshTimeProjection_continuous M x ρ).measurable.aemeasurable).mpr inferInstance⟩

private def meshPhase (r z : ℝ) : ℂ := Complex.exp ((r*z : ℝ) * Complex.I)

private theorem meshTime_phase (x : Point d) (ρ r : ℝ) (z : ℝ × ℝ) :
    meshPhase r (meshTimeProjection M x ρ z) =
      meshPhase (-(r * meshPeakCoefficient M x))
        ((ρ * M.evidence)^(peakExponent M) / (peakExponent M + 1)) *
      (meshPhase (r * meshPeakCoefficient M x) z.1 *
       meshPhase (if (d:ℝ) = 4*M.b then r / M.evidence else 0) z.2) := by
  unfold meshTimeProjection meshPhase
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  by_cases hd : (d:ℝ) = 4*M.b <;> simp only [hd,↓reduceIte,div_eq_mul_inv] <;> push_cast <;> ring

private theorem meshPhase_integral (μ : Measure ℝ) (r : ℝ) :
    (∫ z, meshPhase r z ∂μ) = charFun μ r := by
  simp only [meshPhase,charFun_apply_real,Complex.ofReal_mul]

theorem meshTimeLaw_charFun (x : Point d) (ρ : ℝ) (μ : ProbabilityMeasure ℝ) (r : ℝ) :
    let f := r * meshPeakCoefficient M x
    let g := if (d:ℝ) = 4*M.b then r / M.evidence else 0
    charFun (meshTimeLaw M x ρ μ : Measure ℝ) r =
      Complex.exp ((-f * ((ρ*M.evidence)^(peakExponent M)/(peakExponent M+1)) : ℝ) * Complex.I) *
        (charFun (μ : Measure ℝ) f * (Real.exp (-(g^2/2) * lateVariance M) : ℂ)) := by
  intro f g
  let P := (μ : Measure ℝ).prod (gaussianReal 0 (lateVariance M).toNNReal)
  change charFun (P.map (meshTimeProjection M x ρ)) r = _
  rw [charFun_row (meshTimeProjection_continuous M x ρ).measurable.aemeasurable r]
  change (∫ z, meshPhase r (meshTimeProjection M x ρ z) ∂P) = _
  simp_rw [meshTime_phase]
  rw [integral_const_mul]
  unfold P
  rw [integral_prod_mul (meshPhase f) (meshPhase g),meshPhase_integral,meshPhase_integral,
    charFun_centered _ (lateVariance_pos M).le g]
  rfl

private theorem meshTime_projection_law (x : Point d) (ρ : ℝ) (μ : ProbabilityMeasure ℝ)
    {A E : ∀ n, Noise M.toSamplerData n → ℝ}
    (hA : ∀ n, Measurable (A n)) (hE : ∀ n, Measurable (E n))
    (h : ∀ r s : ℝ, Tendsto (fun n => ∫ ω, meshPhase r (A n ω) * meshPhase s (E n ω)
      ∂runLaw M.toSamplerData n) atTop
        (𝓝 (charFun (μ : Measure ℝ) r * (Real.exp (-(s^2/2) * lateVariance M) : ℂ)))) :
    TendstoInDistribution (fun n ω => meshTimeProjection M x ρ (A n ω,E n ω)) atTop id
      (runLaw M.toSamplerData) (meshTimeLaw M x ρ μ : Measure ℝ) := by
  have hm (n) := (meshTimeProjection_continuous M x ρ).measurable.comp
    ((hA n).prodMk (hE n))
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
  intro r
  rw [Measure.map_id,meshTimeLaw_charFun]
  let f := r * meshPeakCoefficient M x
  let g := if (d:ℝ) = 4*M.b then r / M.evidence else 0
  refine ((h f g).const_mul (meshPhase (-f)
    ((ρ*M.evidence)^(peakExponent M)/(peakExponent M+1)))).congr fun n => ?_
  rw [charFun_row (hm n).aemeasurable r]
  change _ = ∫ ω, meshPhase r (meshTimeProjection M x ρ (A n ω,E n ω)) ∂runLaw M.toSamplerData n
  simp_rw [meshTime_phase]
  rw [integral_const_mul]

theorem mesh_time_law_of_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hdim : 4*M.b ≤ (d:ℝ)) (μ : ProbabilityMeasure ℝ)
    (hjoint : ∀ r s : ℝ, Tendsto (fun n => ∫ ω,
      Complex.exp ((r * meshMoment M (peakExponent M) n ω (meshIndex (ρ * M.evidence) n) : ℝ) *
        Complex.I) * Complex.exp ((s * (Real.sqrt (population n) *
          (normalizedRemainder M δ n ω - M.evidence)) : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 (charFun (μ : Measure ℝ) r * (Real.exp (-(s^2/2) * lateVariance M) : ℂ)))) :
    TendstoInDistribution (fun n ω => (population n)^(peakExponent M) *
      (t n - firstHitTime M (δ n) n ω)) atTop id (runLaw M.toSamplerData)
        (meshTimeLaw M x ρ μ : Measure ℝ) := by
  let A := fun n ω => meshMoment M (peakExponent M) n ω (meshIndex (ρ * M.evidence) n)
  let E := fun n ω => Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)
  have hA (n) : Measurable (A n) := meshMoment_measurable M _ n _
  have hE (n) : Measurable (E n) :=
    ((measurable_normalizedRemainder M δ n).sub_const _).const_mul _
  apply tendstoInDistribution_of_row_perturbation
    (meshTime_projection_law M x ρ μ hA hE hjoint)
    (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
    (fun n => (meshTimeProjection_continuous M x ρ).measurable.comp ((hA n).prodMk (hE n)))
  intro ε he
  simp only [Real.norm_eq_abs,meshTimeProjection,A,E]
  rcases hdim.eq_or_lt with hd|hd
  · have hd' := hd.symm
    have hD : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    have hp : peakExponent M = 1/2 := (div_eq_iff hD.ne').mpr (by linarith)
    simp only [hp,← Real.sqrt_eq_rpow,ite_eq_left hd']
    apply (mesh_time_critical M hx hδ hr hρ ht hd' ε he).congr
    intro n
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq,sub_add_eq_sub_sub,sub_right_comm]
  · simpa only [ite_eq_right hd.ne',add_zero] using
      mesh_time_supercritical M hx hδ hr hρ ht hd ε he

end ParticleReview.Shrinking
