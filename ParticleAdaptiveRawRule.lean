module

public import ParticleAdaptive

/-! # Target A. Raw survivor covariance on the physical row

At birth k+1 the fresh order identifies the victim among the N labels.
Use all N−1 remaining positions with multiplicity, including the future
seed. The covariance is frozen throughout the T attempts of G2T.5. For
positive κ only a singular empirical covariance triggers the identity
fallback. The rule does not depend on a horizon or clipping bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.ProofPlan EvidenceBounds
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ}

open Classical in
def rawFit (κ : ℝ) (n : ℕ) (X : Fin (n+1) → Point d) : Matrix (Fin d) (Fin d) ℝ :=
  if (κ • empiricalCov X).PosDef then κ • empiricalCov X else 1

theorem rawFit_posDef (κ : ℝ) (n : ℕ) (X : Fin (n+1) → Point d) :
    (rawFit κ n X).PosDef := by
  unfold rawFit
  split
  · assumption
  · exact Matrix.PosDef.one

theorem rawFit_eq_of_posDef {κ : ℝ} {n : ℕ} {X : Fin (n+1) → Point d}
    (h : (κ • empiricalCov X).PosDef) : rawFit κ n X = κ • empiricalCov X :=
  ite_eq_left h

/-- In particular the first row, which has just one survivor, uses the
identity in every positive dimension. -/
theorem rawFit_eq_ite_det {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (X : Fin (n+1) → Point d) :
    rawFit κ n X = if (empiricalCov X).det = 0 then 1 else κ • empiricalCov X := by
  have h := ((empiricalCov_posSemidef X).smul hκ.le).posDef_iff_det_ne_zero
  simp [rawFit,h,hκ.ne']

theorem measurable_rawFit (κ : ℝ) (n : ℕ) : Measurable (rawFit (d := d) κ n) := by
  let B (X : Fin (n+1) → Point d) := κ • empiricalCov X
  have hB : Continuous B := (continuous_const (y := κ)).smul continuous_empiricalCov
  have hs : {X | (B X).PosDef} = {X | 0 ≤ B X} ∩ {X | (B X).det ≠ 0} := by
    ext X
    exact ⟨fun h => ⟨h.posSemidef.nonneg,h.det_pos.ne'⟩,
      fun h => (Matrix.nonneg_iff_posSemidef.mp h.1).posDef_iff_det_ne_zero.mpr h.2⟩
  have hm : MeasurableSet {X | (B X).PosDef} := by
    rw [hs]
    exact (isClosed_le continuous_const hB).measurableSet.inter
      (isOpen_ne_fun hB.matrix_det continuous_const).measurableSet
  exact Measurable.ite hm hB.measurable measurable_const

variable (M : Model d) (κ : ℝ)

def rawRule : AdaptiveRule M :=
  gaussianRule M (fun n _ => rawFit κ n) (fun n _ => measurable_rawFit κ n)

def rawMatrix {n : ℕ} (X : Label n → Point d) (o : OrderCode n) :=
  rawFit κ n (X ∘ (victim M.toSamplerData X o).succAbove)

theorem rawMatrix_posDef {n : ℕ} (X : Label n → Point d) (o : OrderCode n) :
    (rawMatrix M κ X o).PosDef :=
  rawFit_posDef κ n _

theorem rawRule_select (n k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (rawRule M κ).select n k X o = gaussianSchedule M (rawMatrix M κ X o) := rfl

/-- Conditional on the history through deletion, integrate the independent
parent choice and walk at this event's raw covariance. -/
theorem rawBirth_law (n k : ℕ) :
    let D := M.toSamplerData
    let A := rawRule M κ
    (fun ω => condDistrib (fun ξ => A.birth n ξ (k+1)) (deletionHistory D n k)
      (runLaw D n) (deletionHistory D n k ω)) =ᵐ[runLaw D n]
      fun ω =>
        let X := A.live n ω k
        let o := (ω.2 k).1
        (gaussianSchedule M (rawMatrix M κ X o)).survivorKernel n (X,o) :=
  (rawRule M κ).condDistrib_birth n k

theorem rawBirth_predict (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    let D := M.toSamplerData
    let A := rawRule M κ
    (runLaw D n)[fun ω => f (A.birth n ω (k+1)) |
      MeasurableSpace.comap (deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω =>
        let X := A.live n ω k
        let o := (ω.2 k).1
        let B := rawMatrix M κ X o
        let i := victim D X o
        (∑ j : Fin (n+1), refreshProduct M
          (List.replicate M.T (randomWalkKernel M (multivariateGaussian 0 B)))
          (M.mass (X i)) f (X (i.succAbove j))) / (n+1 : ℝ) := by
  intro D A
  filter_upwards [A.condExp_birth n k f hf.meas hf.bound] with ω h
  rw [h]
  unfold A
  rw [rawRule_select,gaussianSchedule_moves]
  rfl

end ParticleReview
