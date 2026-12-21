module

public import ParticleAdaptiveClip

/-! # Target A. The clipped empirical survivor covariance

The array contains all n+1 survivors with multiplicity. Its mean and
covariance use the same divisor. Clipping is applied after normalizing the
matrix at the event time k/(n+2) and before restoring its scale. -/

@[expose] public section
noncomputable section
open NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview

variable {d n : ℕ}

def survivorCenter (X : Fin (n+1) → Point d) (i : Fin d) :=
  (∑ j, X j i) / ((n:ℝ)+1)

def empiricalCov (X : Fin (n+1) → Point d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => (∑ a, (X a i - survivorCenter X i) * (X a j - survivorCenter X j)) /
    ((n:ℝ)+1))

theorem empiricalCov_posSemidef (X : Fin (n+1) → Point d) : (empiricalCov X).PosSemidef := by
  let Z : Matrix (Fin (n+1)) (Fin d) ℝ := Matrix.of fun a i => X a i - survivorCenter X i
  have he : empiricalCov X = ((n:ℝ)+1)⁻¹ • (Z.conjTranspose * Z) := by
    ext i j
    simp only [empiricalCov,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      Matrix.conjTranspose_apply,star_trivial,Z,div_eq_inv_mul]
  rw [he]
  exact (Matrix.posSemidef_conjTranspose_mul_self Z).smul (by positivity)

theorem continuous_empiricalCov :
    Continuous (empiricalCov (d := d) (n := n)) := by
  have hc (a : Fin (n+1)) (i : Fin d) :
      Continuous (fun X : Fin (n+1) → Point d => X a i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp (continuous_apply a)
  have hm (i : Fin d) : Continuous (fun X : Fin (n+1) → Point d => survivorCenter X i) :=
    (continuous_finsetSum _ (fun a _ => hc a i)).div_const _
  apply continuous_matrix
  intro i j
  exact (continuous_finsetSum _ (fun a _ =>
    ((hc a i).sub (hm i)).mul ((hc a j).sub (hm j)))).div_const _

@[simp] theorem empiricalCov_singleton (X : Fin 1 → Point d) :
    empiricalCov (n := 0) X = 0 := by
  ext i j
  simp [empiricalCov,survivorCenter]

/-- The empirical fit for birth k+1 on row n. It is defined also at singular
empirical covariance, in particular for the single survivor on row zero. -/
def survivorFit (c C κ : ℝ) (n k : ℕ) (X : Fin (n+1) → Point d) :
    Matrix (Fin d) (Fin d) ℝ :=
  let s := (k:ℝ) / population n
  Real.exp (-2*s/d) • spectralClip c C ((κ * Real.exp (2*s/d)) • empiricalCov X)

theorem continuous_survivorFit (c C κ : ℝ) (n k : ℕ) :
    Continuous (survivorFit (d := d) c C κ n k) := by
  let s := (k:ℝ)/population n
  let B (X : Fin (n+1) → Point d) := (κ * Real.exp (2*s/d)) • empiricalCov X
  have hB : Continuous B := (continuous_const (y := κ * Real.exp (2*s/d))).smul
    (continuous_empiricalCov (n := n) (d := d))
  have hs (X) : (B X).IsHermitian :=
    (empiricalCov_posSemidef X).isHermitian.smul (by simp [IsSelfAdjoint])
  exact (continuous_const (y := Real.exp (-2*s/d))).smul (continuous_spectralClip_comp c C hB hs)

theorem measurable_survivorFit (c C κ : ℝ) (n k : ℕ) :
    Measurable (survivorFit (d := d) c C κ n k) :=
  (continuous_survivorFit c C κ n k).measurable

theorem survivorFit_bounds {c C : ℝ} (hcC : c ≤ C) (κ : ℝ) (n k : ℕ)
    (X : Fin (n+1) → Point d) :
    (Real.exp (-2*((k:ℝ)/population n)/d)*c) • 1 ≤ survivorFit c C κ n k X ∧
    survivorFit c C κ n k X ≤ (Real.exp (-2*((k:ℝ)/population n)/d)*C) • 1 := by
  let s := (k:ℝ)/population n
  have hs : ((κ * Real.exp (2*s/d)) • empiricalCov X).IsHermitian :=
    (empiricalCov_posSemidef X).isHermitian.smul (by simp [IsSelfAdjoint])
  obtain ⟨h₁,h₂⟩ := spectralClip_bounds hcC hs
  have hp := (Real.exp_pos (-2*s/d)).le
  rw [mul_smul,mul_smul]
  exact ⟨smul_le_smul_of_nonneg_left h₁ hp,smul_le_smul_of_nonneg_left h₂ hp⟩

theorem survivorFit_posDef {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (n k : ℕ)
    (X : Fin (n+1) → Point d) : (survivorFit c C κ n k X).PosDef :=
  posDef_of_scalar_lower (mul_pos (Real.exp_pos _) hc) (survivorFit_bounds hcC κ n k X).1

end ParticleReview
