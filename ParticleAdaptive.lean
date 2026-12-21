module

public import ParticleAdaptiveGaussian
public import ParticleAdaptiveBirth
public import ParticleAdaptiveFit
public import ParticleAdaptiveOracle
public import ParticleAdaptiveScale
public import ParticleAdaptiveCancellation
public import ParticleScaleBand

/-! # Clipped covariance on the physical adaptive and oracle rows

At event k+1, deletion uses the fresh order. The fit sees all n+1
survivors before the parent draw. Its value is used without further
updates for all T attempts of this birth. The oracle uses event time
k/(n+2) on its own cloud. No equality of their limiting laws is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.ProofPlan EvidenceBounds
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) (c C κ : ℝ)

def clippedRule : AdaptiveRule M :=
  gaussianRule M (survivorFit c C κ) (measurable_survivorFit c C κ)

def oracleRule : AdaptiveRule M :=
  gaussianRule M (fun n k _ => oracleFit M c C κ ((k:ℝ) / population n))
    (fun _ _ => measurable_const)

def clippedMatrix {n : ℕ} (k : ℕ) (X : Label n → Point d) (o : OrderCode n) :=
  survivorFit c C κ n k (X ∘ (victim M.toSamplerData X o).succAbove)

theorem clippedMatrix_posDef (hc : 0 < c) (hcC : c ≤ C)
    {n : ℕ} (k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (clippedMatrix M c C κ k X o).PosDef :=
  survivorFit_posDef hc hcC κ n k _

theorem clippedRule_select (n k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (clippedRule M c C κ).select n k X o =
      gaussianSchedule M (clippedMatrix M c C κ k X o) := rfl

theorem oracleRule_select (n k : ℕ) (X : Label n → Point d) (o : OrderCode n) :
    (oracleRule M c C κ).select n k X o =
      gaussianSchedule M (oracleFit M c C κ ((k:ℝ)/population n)) := rfl

/-- Equality of measures, with one exceptional set for all birth sets.
The matrix on the right is read from the pre-birth cloud and the order. -/
theorem clippedBirth_law (n k : ℕ) :
    let D := M.toSamplerData
    let A := clippedRule M c C κ
    (fun ω => condDistrib (fun ξ => A.birth n ξ (k+1)) (deletionHistory D n k)
      (runLaw D n) (deletionHistory D n k ω)) =ᵐ[runLaw D n]
      fun ω =>
        let X := A.live n ω k
        let o := (ω.2 k).1
        (gaussianSchedule M (clippedMatrix M c C κ k X o)).survivorKernel n (X,o) :=
  (clippedRule M c C κ).condDistrib_birth n k

/-- A strict-cut Gaussian walk from a uniformly sampled surviving label.
The average counts ties and the denominator is the physical N−1. -/
theorem clippedBirth_predict (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    let D := M.toSamplerData
    let A := clippedRule M c C κ
    (runLaw D n)[fun ω => f (A.birth n ω (k+1)) |
      MeasurableSpace.comap (deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω =>
        let X := A.live n ω k
        let o := (ω.2 k).1
        let B := clippedMatrix M c C κ k X o
        let i := victim D X o
        (∑ j : Fin (n+1), refreshProduct M
          (List.replicate M.T (randomWalkKernel M (multivariateGaussian 0 B)))
          (M.mass (X i)) f (X (i.succAbove j))) / (n+1 : ℝ) := by
  intro D A
  filter_upwards [A.condExp_birth n k f hf.meas hf.bound] with ω h
  rw [h]
  unfold A
  rw [clippedRule_select,gaussianSchedule_moves]
  rfl

/-- The same conditional law uses the prescribed covariance at event time
on the oracle's own row. -/
theorem oracleBirth_law (n k : ℕ) :
    let D := M.toSamplerData
    let A := oracleRule M c C κ
    (fun ω => condDistrib (fun ξ => A.birth n ξ (k+1)) (deletionHistory D n k)
      (runLaw D n) (deletionHistory D n k ω)) =ᵐ[runLaw D n]
      fun ω => (gaussianSchedule M (oracleFit M c C κ ((k:ℝ)/population n))).survivorKernel
        n (A.live n ω k,(ω.2 k).1) :=
  (oracleRule M c C κ).condDistrib_birth n k

theorem oracleClock_equation {b : ℝ} (hb : 0 ≤ b) :
    let S s := gaussianSchedule M (oracleFit M c C κ s)
    ScaleEquation b (scaleVar S b) (scalePair S b) :=
  scaleClock_equation _ (gaussianSchedule_measurable M (continuous_oracleFit M c C κ).measurable)
    (fun _ => gaussianSchedule_reversible M _) hb

/-- Matching clipping endpoints make the two rules identical on every
primitive path. The equality does not require a positive empirical rank. -/
theorem clippedRule_eq_oracle (σ : ℝ) :
    clippedRule M (σ^2) (σ^2) κ = oracleRule M (σ^2) (σ^2) κ := by
  have he : survivorFit (d := d) (σ^2) (σ^2) κ =
      (fun (n k : ℕ) (_ : Fin (n+1) → Point d) => oracleFit M (σ^2) (σ^2) κ ((k:ℝ)/population n)) := by
    funext n k X
    obtain ⟨hl,hu⟩ := oracleFit_bounds M (le_refl (σ^2)) κ ((k:ℝ)/population n)
    rw [survivorFit_equal_clip,scaleCovariance_eq]
    exact le_antisymm hl hu
  unfold clippedRule oracleRule
  congr 1

/-- Common matrix interval for the fitted and oracle kernels through
the completed index at a fixed horizon, including the singleton row. -/
theorem clippedMatrix_horizon (hc : 0 < c) (hcC : c ≤ C) {H : ℝ} (hH : 0 ≤ H)
    {n k : ℕ} (hk : k ≤ completed n H) (X : Label n → Point d) (o : OrderCode n) :
    let lo := (Real.exp (-2*H/d)*c) • (1 : Matrix (Fin d) (Fin d) ℝ)
    let hi := C • (1 : Matrix (Fin d) (Fin d) ℝ)
    let s := (k:ℝ) / population n
    clippedMatrix M c C κ k X o ∈ Set.Icc lo hi ∧
      oracleFit M c C κ s ∈ Set.Icc lo hi := by
  intro lo hi s
  have hp : 0 < population n := by unfold population; positivity
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hp.le
  have hu : s ≤ H := by
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm]
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hp.le hH))
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hl : lo ≤ (Real.exp (-2*s/d)*c) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply smul_le_smul_of_nonneg_right _ zero_le_one
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by linarith) hd)) hc.le
  have hh : (Real.exp (-2*s/d)*C) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hi := by
    apply smul_le_smul_of_nonneg_right _ zero_le_one
    exact mul_le_of_le_one_left (hc.le.trans hcC) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd))
  obtain ⟨a,b⟩ := survivorFit_bounds hcC κ n k (X ∘ (victim M.toSamplerData X o).succAbove)
  obtain ⟨e,f⟩ := oracleFit_bounds M hcC κ s
  exact ⟨⟨hl.trans a,b.trans hh⟩,⟨hl.trans e,f.trans hh⟩⟩

/-- Evaluate the two predictions at the same realized physical cut.
This bound is pathwise and concerns the deterministic fluid term only. -/
theorem clippedBirth_fluid_error {n : ℕ} (k : ℕ) (X : Label n → Point d) (o : OrderCode n)
    {f : Point d → ℝ} (hf : BB f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let s := (k:ℝ) / population n
    let q := M.mass (X (victim M.toSamplerData X o))
    let S := (clippedRule M c C κ).select n k X o
    let R := (oracleRule M c C κ).select n k X o
    |fluidRecordMean M s (cutTest M q (adaptiveDifference S R q f))| ≤
      (q-r s)^2 / (2*(r s)^2) * (2*B) := by
  intro s q S R
  apply adaptiveDifference_quadratic S R (gaussianSchedule_reversible M _)
    (gaussianSchedule_reversible M _) s (M.mass_lt_one _).le hf
  intro x
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (abs_refreshProduct_le M _ S.markov_moves q hb x)
    (abs_refreshProduct_le M _ R.markov_moves q hb x))

end ParticleReview
