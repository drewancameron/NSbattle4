module

public import ParticleMeshJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # A phase process for mixed phases

The process multiplies an initial bounded test by the accumulated phase of the
first `k` increments and by the Gaussian factors still to come. Its conditional
drift norm at event `k+1` is bounded by the error of the one-step characteristic function given
the deletion history, and its variation is bounded by the first absolute
moments of the increments plus the Gaussian exponents.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
namespace ParticleReview.Shrinking

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem phase_step_drift {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A Y : Ω → ℂ} (hA : Measurable[m] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (iY : Integrable Y μ) (z : ℂ) :
    ∫ ω, ‖μ[fun ω => A ω * (Y ω - z) | m] ω‖ ∂μ ≤ ∫ ω, ‖μ[Y | m] ω - z‖ ∂μ := by
  have h : AEStronglyMeasurable[mΩ] A μ := (hA.mono hm le_rfl).aestronglyMeasurable
  have iYz : Integrable (fun ω => Y ω - z) μ := iY.sub (integrable_const z)
  have iAY : Integrable (A * fun ω => Y ω - z) μ := iYz.bdd_mul h (ae_of_all _ bA)
  have he : μ[A * (fun ω => Y ω - z) | m] =ᵐ[μ] A * μ[fun ω => Y ω - z | m] :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hA.stronglyMeasurable iAY iYz
  have hs : μ[fun ω => Y ω - z | m] =ᵐ[μ] μ[Y | m] - fun _ => z := by
    have h₀ := condExp_sub iY (integrable_const z) m
    rw [condExp_const hm] at h₀
    exact h₀
  refine integral_mono_ae integrable_condExp.norm
    ((integrable_condExp.sub (integrable_const z)).norm) ?_
  filter_upwards [he, hs] with ω h₁ h₂
  change ‖μ[A * (fun ω => Y ω - z) | m] ω‖ ≤ _
  rw [h₁, Pi.mul_apply, h₂, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bA ω)

end

variable {d : ℕ}

/-- The initial test times the phase of the first `k` increments and the Gaussian
factors of the increments from `k` to `K`. -/
def bandPhasePath (D : SamplerData d) (n K : ℕ) (P : Noise D n → ℂ) (X : ℕ → Noise D n → ℝ)
    (t b : ℕ → ℝ) (k : ℕ) (ω : Noise D n) : ℂ :=
  P ω * Complex.exp (((∑ i ∈ Finset.range k, t i * X i ω : ℝ)) * Complex.I) *
    (Real.exp (∑ i ∈ Finset.Ico k K, -(t i ^ 2 / 2) * b i) : ℂ)

variable {D : SamplerData d} {n K : ℕ} {P : Noise D n → ℂ} {X : ℕ → Noise D n → ℝ}
  {t b : ℕ → ℝ}

private theorem phase_measurable (hP : Measurable[completedFiltration D n 0] P)
    (hX : ∀ i, Measurable[completedFiltration D n (i+1)] (X i)) (k : ℕ) (c : ℂ) :
    Measurable[completedFiltration D n k] fun ω =>
      P ω * Complex.exp (((∑ i ∈ Finset.range k, t i * X i ω : ℝ)) * Complex.I) * c := by
  have hS : Measurable[completedFiltration D n k]
      fun ω => ∑ i ∈ Finset.range k, t i * X i ω :=
    Finset.measurable_sum _ fun i hi => ((hX i).mono
      ((completedFiltration D n).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
      le_rfl).const_mul _
  exact ((hP.mono ((completedFiltration D n).mono (Nat.zero_le k)) le_rfl).mul
    (Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp hS).mul_const _))).mul_const c

private theorem phase_exponent_nonpos (hb : ∀ i, 0 ≤ b i) (s : Finset ℕ) :
    ∑ i ∈ s, -(t i ^ 2 / 2) * b i ≤ 0 :=
  Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (hb i)

private theorem phase_norm_le (bP : ∀ ω, ‖P ω‖ ≤ 1) (x : ℝ) {y : ℝ} (hy : y ≤ 0)
    (ω : Noise D n) :
    ‖P ω * Complex.exp ((x : ℂ) * Complex.I) * (Real.exp y : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_nonneg _) (bP ω)).trans
    (Real.exp_le_one_iff.mpr hy)

theorem bandPhasePath_bound (bP : ∀ ω, ‖P ω‖ ≤ 1) (hb : ∀ i, 0 ≤ b i) (k : ℕ)
    (ω : Noise D n) : ‖bandPhasePath D n K P X t b k ω‖ ≤ 1 :=
  phase_norm_le bP _ (phase_exponent_nonpos hb _) ω

theorem bandPhasePath_adapted (hP : Measurable[completedFiltration D n 0] P)
    (hX : ∀ i, Measurable[completedFiltration D n (i+1)] (X i)) (k : ℕ) :
    Measurable[completedFiltration D n k] (bandPhasePath D n K P X t b k) :=
  phase_measurable hP hX k _

theorem bandPhasePath_initial (ω : Noise D n) :
    bandPhasePath D n K P X t b 0 ω =
      P ω * (Real.exp (∑ i ∈ Finset.range K, -(t i ^ 2 / 2) * b i) : ℂ) := by
  simp [bandPhasePath]

theorem bandPhasePath_final (ω : Noise D n) :
    bandPhasePath D n K P X t b K ω =
      P ω * Complex.exp (((∑ i ∈ Finset.range K, t i * X i ω : ℝ)) * Complex.I) := by
  simp [bandPhasePath]

/-- One step changes only the factor of the current increment. -/
theorem bandPhasePath_step {k : ℕ} (hk : k < K) (ω : Noise D n) :
    bandPhasePath D n K P X t b (k+1) ω - bandPhasePath D n K P X t b k ω =
      P ω * Complex.exp (((∑ i ∈ Finset.range k, t i * X i ω : ℝ)) * Complex.I) *
        (Real.exp (∑ i ∈ Finset.Ico (k+1) K, -(t i ^ 2 / 2) * b i) : ℂ) *
      (Complex.exp ((t k * X k ω : ℝ) * Complex.I) -
        (Real.exp (-(t k ^ 2 / 2) * b k) : ℂ)) := by
  unfold bandPhasePath
  rw [Finset.sum_range_succ, Finset.sum_eq_sum_Ico_succ_bot hk, Real.exp_add]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  ring

theorem bandPhasePath_drift (hP : Measurable[completedFiltration D n 0] P)
    (bP : ∀ ω, ‖P ω‖ ≤ 1) (hX : ∀ i, Measurable[completedFiltration D n (i+1)] (X i))
    (hb : ∀ i, 0 ≤ b i) :
    meshDrift D n K (bandPhasePath D n K P X t b) ≤
      ∑ i ∈ Finset.range K, ∫ ω,
        ‖(runLaw D n)[fun y => Complex.exp ((t i * X i y : ℝ) * Complex.I) |
          deletionSigma D n i] ω - (Real.exp (-(t i ^ 2 / 2) * b i) : ℂ)‖ ∂runLaw D n := by
  unfold meshDrift
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  have hm : deletionSigma D n k ≤ (inferInstance : MeasurableSpace (Noise D n)) :=
    (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hY : Measurable fun y : Noise D n =>
      Complex.exp ((t k * X k y : ℝ) * Complex.I) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (((hX k).mono ((completedFiltration D n).le _) le_rfl).const_mul _)).mul_const _)
  have iY : Integrable (fun y : Noise D n =>
      Complex.exp ((t k * X k y : ℝ) * Complex.I)) (runLaw D n) :=
    .of_bound hY.aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have he : bandPhasePath D n K P X t b (k+1) - bandPhasePath D n K P X t b k =
      fun ω => (P ω * Complex.exp (((∑ i ∈ Finset.range k, t i * X i ω : ℝ)) * Complex.I) *
        (Real.exp (∑ i ∈ Finset.Ico (k+1) K, -(t i ^ 2 / 2) * b i) : ℂ)) *
      (Complex.exp ((t k * X k ω : ℝ) * Complex.I) -
        (Real.exp (-(t k ^ 2 / 2) * b k) : ℂ)) :=
    funext fun ω => bandPhasePath_step hk ω
  rw [he]
  exact phase_step_drift hm
    ((phase_measurable hP hX k _).mono (completed_le_deletionSigma D n k) le_rfl)
    (fun ω => phase_norm_le bP _ (phase_exponent_nonpos hb _) ω) iY _

theorem bandPhasePath_variation (bP : ∀ ω, ‖P ω‖ ≤ 1)
    (iX : ∀ i, Integrable (X i) (runLaw D n)) (hb : ∀ i, 0 ≤ b i) :
    meshVariation D n K (bandPhasePath D n K P X t b) ≤
      ∑ i ∈ Finset.range K,
        (|t i| * (∫ ω, |X i ω| ∂runLaw D n) + t i ^ 2 / 2 * b i) := by
  unfold meshVariation
  refine Finset.sum_le_sum fun k hk => ?_
  have hk := Finset.mem_range.mp hk
  have hc : 0 ≤ t k ^ 2 / 2 * b k := mul_nonneg (by positivity) (hb k)
  have hi : Integrable (fun ω => |t k| * |X k ω| + t k ^ 2 / 2 * b k) (runLaw D n) :=
    ((iX k).abs.const_mul _).add (integrable_const _)
  have hp : ∀ ω, ‖(bandPhasePath D n K P X t b (k+1) - bandPhasePath D n K P X t b k) ω‖ ≤
      |t k| * |X k ω| + t k ^ 2 / 2 * b k := by
    intro ω
    rw [Pi.sub_apply, bandPhasePath_step hk, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (phase_norm_le bP _ (phase_exponent_nonpos hb _) ω)).trans ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (add_le_add ?_ ?_)
    · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t k * X k ω)
      rw [mul_comm] at h
      exact h.trans_eq (by rw [Real.norm_eq_abs, abs_mul])
    · have hz : -(t k ^ 2 / 2) * b k = -(t k ^ 2 / 2 * b k) := by ring
      rw [hz, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr hc)))]
      linarith [Real.add_one_le_exp (-(t k ^ 2 / 2 * b k))]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _) hi
    (ae_of_all _ hp)).trans_eq ?_
  rw [integral_add ((iX k).abs.const_mul _) (integrable_const _), integral_const_mul,
    integral_const]
  simp

end ParticleReview.Shrinking
