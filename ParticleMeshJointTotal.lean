module

public import ParticleMeshJointTest
public import ParticleTotal
public import ParticleLateTransferChar
public import RefreshGaussianRows
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Joint characteristic functions of a mesh test and a completed signed total -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking

/-- Weighted characteristic functions on the same row. -/
theorem mesh_phase_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z : Ω → ℝ} (hm : Measurable X) (hm' : Measurable Z)
    (h : MemLp (X-Z) 2 μ) {A : Ω → ℂ} (ha : Measurable A) {C : ℝ}
    (ba : ∀ ω, ‖A ω‖ ≤ C) (u : ℝ) :
    ‖(∫ ω, A ω * Complex.exp ((u * X ω : ℝ) * Complex.I) ∂μ) -
      (∫ ω, A ω * Complex.exp ((u * Z ω : ℝ) * Complex.I) ∂μ)‖ ≤
      C * |u| * lpNorm (X-Z) 2 μ := by
  have hi {g : Ω → ℝ} (hg : Measurable g) :
      Integrable (fun ω => A ω * Complex.exp ((u*g ω : ℝ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) C (ae_of_all _ fun ω => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ba ω)
  rw [← integral_sub (hi hm) (hi hm')]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ ω, C * |u| * ‖(X-Z) ω‖ ∂μ := by
      refine integral_mono ((hi hm).sub (hi hm')).norm
        (((h.integrable (by norm_num)).norm).const_mul _) ?_
      intro ω
      simp only [Pi.sub_apply, ← mul_sub]
      have he :
          Complex.exp (((u * X ω : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((u * Z ω : ℝ) : ℂ) * Complex.I) =
          (Complex.exp (Complex.I * ↑(u * (X ω - Z ω))) - 1) *
            Complex.exp (((u * Z ω : ℝ) : ℂ) * Complex.I) := by
        rw [sub_mul,one_mul,← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [he, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_assoc]
      exact mul_le_mul (ba ω) (by simpa only [norm_mul,Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * (X ω - Z ω))))
        (norm_nonneg _) ((norm_nonneg _).trans (ba ω))
    _ ≤ _ := by
      rw [integral_const_mul]
      let := nonempty_of_isProbabilityMeasure μ
      have hC := (norm_nonneg _).trans (ba (Classical.arbitrary _))
      exact mul_le_mul_of_nonneg_left (late_integral_norm_le h) (by positivity)

namespace PhaseTest
variable {d : ℕ} {M : Model d} {H : ℝ}

/-- The completed signed total may replace the entire driving projection
without removing the evolving test. -/
theorem total (T : PhaseTest M.toSamplerData H) (S : RefreshSchedule M)
    (hrev : S.Reversible) (hH : 0 ≤ H) {g : Point d → ℝ} (hg : Measurable g)
    {C : ℝ} (bg : ∀ x, |g x| ≤ C) (u : ℝ) :
    Tendsto (fun n => ∫ ω, (T.value n (completed n H) ω - T.centre n) *
      Complex.exp ((u * (Real.sqrt (population n) *
        (totalAt S H g n ω - ∫ x, g x ∂M.prior)) : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  let D := M.toSamplerData
  let w := totalCurve S H g
  let X n ω := Real.sqrt (population n) * (totalAt S H g n ω - ∫ x, g x ∂M.prior)
  let Z := S.generalDrivingNoise H (w 0) w
  let A n ω := T.value n (completed n H) ω - T.centre n
  have ht : H ∈ Icc 0 H := ⟨hH, le_rfl⟩
  have h₀ : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl, hH⟩
  obtain ⟨hw,⟨B,bw⟩,_,he⟩ := totalComparison S hrev H hH H ht g hg ⟨C,bg⟩
  have h := T.driving S hrev hH (hw 0 h₀) (bw 0 h₀) w hw bw u
  have hX n : Measurable (X n) := ((measurable_totalAt S H hg n).sub_const _).const_mul _
  have hZ n : Measurable (Z n) :=
    S.measurable_generalDrivingNoise ⟨H,ht⟩ _ _ n (hw 0 h₀) hw ⟨B,bw⟩
  have hA n : Measurable (A n) :=
    ((T.adapted n _).mono ((completedFiltration D n).le _) le_rfl).sub_const _
  have hlim : Tendsto (fun n => (∫ ω, A n ω * Complex.exp ((u * X n ω : ℝ) * Complex.I)
      ∂runLaw D n) - ∫ ω, A n ω * Complex.exp ((u * Z n ω : ℝ) * Complex.I) ∂runLaw D n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      mesh_phase_transfer (hX n) (hZ n) (he.1 n) (hA n) (T.diff_le n _) u) ?_
    have he' := he.2.const_mul (2 * |u|)
    rw [mul_zero] at he'
    exact he'
  have hh := hlim.add h
  change Tendsto (fun n => (∫ ω, A n ω * Complex.exp ((u * X n ω : ℝ) * Complex.I)
      ∂runLaw D n) - (∫ ω, A n ω * Complex.exp ((u * Z n ω : ℝ) * Complex.I) ∂runLaw D n)
      + ∫ ω, A n ω * Complex.exp ((u * Z n ω : ℝ) * Complex.I) ∂runLaw D n)
      atTop (𝓝 (0+0)) at hh
  simp only [sub_add_cancel, add_zero] at hh
  exact hh

/-- Explicit characteristic-function comparison with the initial product
on the original Gaussian row. This also gives the marginal at u = 0. -/
theorem evidence (T : PhaseTest M.toSamplerData H) (hH : 0 ≤ H) (u : ℝ) :
    let X := fun n ω => Real.sqrt (population n) *
      (totalAt (.gaussian M) H M.likelihood n ω - M.evidence)
    Tendsto (fun n => (∫ ω, T.value n (completed n H) ω *
        Complex.exp ((u * X n ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n) -
      T.centre n * (∫ ω, Complex.exp ((u * X n ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  intro X
  refine (T.total (.gaussian M) (RefreshSchedule.gaussian_reversible M) hH
    M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded u).congr fun n => ?_
  have hx : Measurable (X n) := ((measurable_totalAt (.gaussian M) H
    M.toSamplerData.likelihood_measurable n).sub_const _).const_mul _
  have hi : Integrable (fun ω => Complex.exp ((u * X n ω : ℝ) * Complex.I))
      (runLaw M.toSamplerData n) := .of_bound (by fun_prop) 1
        (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hj : Integrable (fun ω => T.value n (completed n H) ω *
      Complex.exp ((u * X n ω : ℝ) * Complex.I)) (runLaw M.toSamplerData n) :=
    hi.bdd_mul ((T.adapted n _).mono ((completedFiltration M.toSamplerData n).le _)
      le_rfl).aestronglyMeasurable (ae_of_all _ (T.bound n _))
  rw [← integral_const_mul, ← integral_sub hj (hi.const_mul _)]
  simp_rw [sub_mul]
  rfl

end PhaseTest

namespace MeshTest
variable {d : ℕ} {M : Model d} {H : ℝ}

/-- The completed signed total may replace the entire driving projection
without removing the evolving test. -/
theorem total (T : MeshTest M.toSamplerData H) (S : RefreshSchedule M)
    (hrev : S.Reversible) (hH : 0 ≤ H) {g : Point d → ℝ} (hg : Measurable g)
    {C : ℝ} (bg : ∀ x, |g x| ≤ C) (u : ℝ) :
    Tendsto (fun n => ∫ ω, (T.value n (completed n H) ω - T.centre n) *
      Complex.exp ((u * (Real.sqrt (population n) *
        (totalAt S H g n ω - ∫ x, g x ∂M.prior)) : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  exact T.phase.total S hrev hH hg bg u

/-- Explicit characteristic-function comparison with the initial product
on the original Gaussian row. This also gives the marginal at u = 0. -/
theorem evidence (T : MeshTest M.toSamplerData H) (hH : 0 ≤ H) (u : ℝ) :
    let X := fun n ω => Real.sqrt (population n) *
      (totalAt (.gaussian M) H M.likelihood n ω - M.evidence)
    Tendsto (fun n => (∫ ω, T.value n (completed n H) ω *
        Complex.exp ((u * X n ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n) -
      T.centre n * (∫ ω, Complex.exp ((u * X n ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  exact T.phase.evidence hH u

end MeshTest
end ParticleReview.Shrinking
