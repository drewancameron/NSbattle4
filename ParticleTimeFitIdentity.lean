module

public import ParticleTimeFitShape
public import ParticleMeshEndpoint
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Identification of the fitted shape at the population mesh

The observable fit uses logarithms for the positive mass and peak
coefficient and a standard Gaussian coordinate. At the limiting parameter
its pushforward is exactly the endpoint law with independent evidence noise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The two positive parameters in log coordinates, followed by the
standard deviation of the independent Gaussian contribution. -/
def timeFitParameter (x : Point d) (ρ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.log (ρ * M.evidence), Real.log (meshPeakCoefficient M x),
    if (d:ℝ) = 4 * M.b then Real.sqrt (lateVariance M / M.evidence^2) else 0)

/-- Rescale only the second coordinate, leaving the rank law unchanged. -/
private theorem timeFit_gaussian_prod (P : Measure ℝ) [IsProbabilityMeasure P] :
    P.prod (gaussianReal 0 (lateVariance M).toNNReal) =
      (P.prod (gaussianReal 0 1)).map (Prod.map id (Real.sqrt (lateVariance M) * ·)) := by
  have hV := (lateVariance_pos M).le
  have he : (gaussianReal 0 1).map (Real.sqrt (lateVariance M) * ·) =
      gaussianReal 0 (lateVariance M).toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext ((Real.sq_sqrt hV).trans (Real.coe_toNNReal _ hV).symm)
  have hm : Measurable (Real.sqrt (lateVariance M) * · : ℝ → ℝ) := by fun_prop
  rw [← Measure.map_prod_map _ _ measurable_id hm,Measure.map_id,he]

/-- The shape law at the parameter limit is the exact mesh endpoint
law. The critical dimension uses the evidence term once. -/
theorem timeFitLaw_endpoint (x : Point d) {ρ : ℝ} (hr : 0 < ρ) :
    timeFitLaw (fun u => meshRankLaw M u.property (peakExponent_pos M))
      (peakExponent M) (timeFitParameter M x ρ) = meshEndpointLaw M x hr := by
  let z := timeFitParameter M x ρ
  let R := fun u : Set.Ioi (0:ℝ) => meshRankLaw M u.property (peakExponent_pos M)
  let u : Set.Ioi (0:ℝ) := ⟨ρ * M.evidence,meshMass_pos M hr⟩
  have hu : (⟨Real.exp z.1,Real.exp_pos _⟩ : Set.Ioi (0:ℝ)) = u :=
    Subtype.ext (Real.exp_log (meshMass_pos M hr))
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hm : Measurable (Prod.map (id : ℝ → ℝ) (Real.sqrt (lateVariance M) * ·)) := by
    fun_prop
  apply Subtype.ext
  change ((R ⟨Real.exp z.1,Real.exp_pos _⟩ : Measure ℝ).prod (gaussianReal 0 1)).map
      (timeFitShape (peakExponent M) z) =
    ((R u : Measure ℝ).prod (gaussianReal 0 (lateVariance M).toNNReal)).map
      (meshTimeProjection M x ρ)
  rw [hu,timeFit_gaussian_prod M,Measure.map_map (meshTimeProjection_continuous M x ρ).measurable hm]
  congr 1
  funext w
  simp only [timeFitShape,z,timeFitParameter,Real.exp_log (meshMass_pos M hr),
    Real.exp_log (meshPeakCoefficient_pos M x),Function.comp_apply,meshTimeProjection,
    Prod.map_fst,Prod.map_snd,id_eq]
  split
  · rw [Real.sqrt_div (lateVariance_pos M).le,Real.sqrt_sq hz.le,div_mul_eq_mul_div]
  · rw [zero_mul]

end ParticleReview.Shrinking
