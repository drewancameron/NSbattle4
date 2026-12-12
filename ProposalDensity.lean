module

public import ProposalSymmetry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Absolute continuity of the Gaussian walk increments -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace NestedSampling.SamplerData

variable {d : ℕ}

private theorem pi_normal_ac (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) ≪ (volume : Measure (Fin d → ℝ)) := by
  induction d with
  | zero =>
    rw [Measure.pi_of_empty _ 0, Measure.volume_pi_eq_dirac 0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have h := ((gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih).map e.symm.measurable
    exact hg.map_eq ▸ hv.map_eq ▸ h

/-- Positive definiteness makes the covariance square root invertible, so the centred
Gaussian proposal assigns zero mass to every Lebesgue-null set. -/
theorem proposal_absolutelyContinuous (D : SamplerData d) : D.proposal ≪ volume := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.S)
  have hstd : stdGaussian (Point d) ≪ volume := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← map_pi_eq_stdGaussian, ← hmp.map_eq]
    exact (pi_normal_ac d).map hmp.measurable
  have hunit : IsUnit L := by
    change IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toRingEquiv (CFC.sqrt D.S))
    rw [isUnit_map_iff]
    exact (CFC.isUnit_sqrt_iff _ D.S_pos.posSemidef.nonneg).mpr D.S_pos.isUnit
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    obtain ⟨u, hu⟩ := hunit
    rw [← hu]
    exact (ContinuousLinearEquiv.unitsEquiv ℝ _ u).toLinearEquiv.isUnit_det'.ne_zero
  change (stdGaussian (Point d)).map (fun x => 0 + L x) ≪ _
  simp only [zero_add]
  refine (hstd.map L.continuous.measurable).trans ?_
  change Measure.map L.toLinearMap volume ≪ volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet]
  exact Measure.smul_absolutelyContinuous

/-- The candidate position has an absolutely continuous law for every fixed walk state. -/
theorem translated_proposal_absolutelyContinuous (D : SamplerData d) (x : Point d) :
    D.proposal.map (fun e => x + e) ≪ volume := by
  simpa only [map_add_left_eq_self] using
    D.proposal_absolutelyContinuous.map (measurable_const_add x)

end NestedSampling.SamplerData
