module

public import Challenge
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! # Target A. Spectral clipping on the real symmetric matrices

Continuous functional calculus acts by the same scalar clipping function
on every eigenspace, including at repeated eigenvalues. -/

@[expose] public section
noncomputable section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview

variable {d : ℕ}

def spectralClip (c C : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x : ℝ => max c (min C x)) B

theorem continuous_spectralClip_comp {Ω : Type*} [TopologicalSpace Ω] (c C : ℝ)
    {B : Ω → Matrix (Fin d) (Fin d) ℝ} (hB : Continuous B)
    (hs : ∀ x, (B x).IsHermitian) :
    Continuous (fun x => spectralClip c C (B x)) := by
  have hf : Continuous (fun x : ℝ => max c (min C x)) := by fun_prop
  exact hB.cfc_of_mem_nhdsSet (s := Set.univ) _ Filter.univ_mem
    (fun x => (hs x).isSelfAdjoint) hf.continuousOn

theorem spectralClip_bounds {c C : ℝ} (hcC : c ≤ C)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian) :
    c • 1 ≤ spectralClip c C B ∧ spectralClip c C B ≤ C • 1 := by
  have hf : Continuous (fun x : ℝ => max c (min C x)) := by fun_prop
  rw [← Algebra.algebraMap_eq_smul_one,← Algebra.algebraMap_eq_smul_one]
  exact ⟨algebraMap_le_cfc _ c B (fun x _ => le_max_left _ _) hf.continuousOn hB.isSelfAdjoint,
    cfc_le_algebraMap _ C B (fun x _ => max_le hcC (min_le_left _ _)) hf.continuousOn
      hB.isSelfAdjoint⟩

theorem posDef_of_scalar_lower {c : ℝ} (hc : 0 < c) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : c • 1 ≤ B) : B.PosDef := by
  have hi : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have h := hi.add_posSemidef (Matrix.le_iff.mp hB)
  rwa [add_sub_cancel] at h

end ParticleReview
