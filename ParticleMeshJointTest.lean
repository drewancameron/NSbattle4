module

public import ParticleMeshJointInitial
public import ParticleMeshJointLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Factorization with the initial cloud and completed innovations -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {D : SamplerData d} {H : ℝ}

/-- An evolving test with a multiplicative initial value. The conditions allow
a deterministic prefactor and different rare marks on each row. -/
structure MeshTest (D : SamplerData d) (H : ℝ) where
  value : ∀ n, ℕ → Noise D n → ℂ
  adapted : ∀ n k, Measurable[completedFiltration D n k] (value n k)
  bound : ∀ n k ω, ‖value n k ω‖ ≤ 1
  drift : Tendsto (fun n => meshDrift D n (completed n H) (value n)) atTop (𝓝 0)
  variation : Tendsto (fun n => meshVariation D n (completed n H) (value n) /
      Real.sqrt (population n)) atTop (𝓝 0)
  factor : ℕ → Point d → ℂ
  measurable : ∀ n, Measurable (factor n)
  contract : ∀ n x, ‖factor n x‖ ≤ 1
  rare : ∃ A : ℝ, ∀ᶠ n in atTop, population n * (∫ x, ‖factor n x - 1‖ ∂D.prior) ≤ A
  coeff : ℕ → ℂ
  coeff_le : ∀ n, ‖coeff n‖ ≤ 1
  initial : ∀ n ω, value n 0 ω = coeff n * ∏ i : Label n, factor n (ω.1 i)

/-- A prefix test for which the initial factors have mean absolute discrepancy
o(1/√N). Product estimates for mesh observables retain the stronger field
`MeshTest.rare`. -/
structure PhaseTest (D : SamplerData d) (H : ℝ) where
  value : ∀ n, ℕ → Noise D n → ℂ
  adapted : ∀ n k, Measurable[completedFiltration D n k] (value n k)
  bound : ∀ n k ω, ‖value n k ω‖ ≤ 1
  drift : Tendsto (fun n => meshDrift D n (completed n H) (value n)) atTop (𝓝 0)
  variation : Tendsto (fun n => meshVariation D n (completed n H) (value n) /
      Real.sqrt (population n)) atTop (𝓝 0)
  factor : ℕ → Point d → ℂ
  measurable : ∀ n, Measurable (factor n)
  contract : ∀ n x, ‖factor n x‖ ≤ 1
  small : Tendsto (fun n => Real.sqrt (population n) *
    (∫ x, ‖factor n x - 1‖ ∂D.prior)) atTop (𝓝 0)
  coeff : ℕ → ℂ
  coeff_le : ∀ n, ‖coeff n‖ ≤ 1
  initial : ∀ n ω, value n 0 ω = coeff n * ∏ i : Label n, factor n (ω.1 i)

namespace PhaseTest

variable (T : PhaseTest D H)

def centre (n : ℕ) := T.coeff n * (∫ x, T.factor n x ∂D.prior)^(n+2)

theorem centre_le (n : ℕ) : ‖T.centre n‖ ≤ 1 := by
  rw [centre,norm_mul,norm_pow]
  refine (mul_le_of_le_one_left (by positivity) (T.coeff_le n)).trans
    (pow_le_one₀ (norm_nonneg _) ?_)
  simpa using norm_integral_le_of_norm_le_const (μ := D.prior) (ae_of_all _ (T.contract n))

theorem diff_le (n k : ℕ) (ω : Noise D n) : ‖T.value n k ω - T.centre n‖ ≤ 2 :=
  (norm_sub_le ..).trans ((add_le_add (T.bound n k ω) (T.centre_le n)).trans_eq (by norm_num))

private def weighted (g : Point d → ℝ) (u : ℝ) (n k : ℕ) (ω : Noise D n) :=
  meshInitialPhase D g u n ω / 2 * (T.value n k ω - T.centre n)

private theorem phase_norm (g : Point d → ℝ) (u : ℝ) (n : ℕ) (ω : Noise D n) :
    ‖meshInitialPhase D g u n ω / 2‖ = (1:ℝ) / 2 := by
  rw [norm_div, meshInitialPhase, Complex.norm_exp_ofReal_mul_I]
  norm_num

private theorem weighted_initial {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (bg : ∀ x, |g x| ≤ B) (u : ℝ) :
    Tendsto (fun n => ∫ ω, T.weighted g u n 0 ω ∂runLaw D n) atTop (𝓝 0) := by
  have h := phase_initial_limit D hg bg u T.factor T.measurable T.contract T.small
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
  have he (ω : Noise D n) : T.weighted g u n 0 ω = T.coeff n / 2 *
      (((∏ i : Label n, T.factor n (ω.1 i)) - (∫ x, T.factor n x ∂D.prior)^(n+2)) *
        meshInitialPhase D g u n ω) := by
    rw [weighted, T.initial, centre]; ring
  simp_rw [he]
  rw [integral_const_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_div]
  norm_num
  linarith [T.coeff_le n]

private theorem weighted_cost {g : Point d → ℝ} (hg : Measurable g) (u : ℝ) (n K : ℕ) :
    meshDrift D n K (T.weighted g u n) = 1 / 2 * meshDrift D n K (T.value n) ∧
    meshVariation D n K (T.weighted g u n) = 1 / 2 * meshVariation D n K (T.value n) := by
  let P := fun ω => meshInitialPhase D g u n ω / 2
  let μ := runLaw D n
  have he k : T.weighted g u n (k+1) - T.weighted g u n k =
      P * (T.value n (k+1) - T.value n k) := by
    ext1 ω
    simp only [Pi.sub_apply, Pi.mul_apply, weighted, P]
    ring
  constructor
  · rw [meshDrift, meshDrift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hP : Measurable[deletionSigma D n k] P :=
      ((meshInitialPhase_measurable D hg u n).div_const _).mono
        (((completedFiltration D n).mono (Nat.zero_le k)).trans (completed_le_deletionSigma D n k))
        le_rfl
    have hi j : Integrable (T.value n j) μ :=
      .of_bound ((T.adapted n j).mono ((completedFiltration D n).le j)
        le_rfl).aestronglyMeasurable 1 (ae_of_all _ (T.bound n j))
    have hj := (hi (k+1)).sub (hi k)
    have hm := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
    have hp : μ[P * (T.value n (k+1) - T.value n k) | deletionSigma D n k] =ᵐ[μ]
        P * μ[T.value n (k+1) - T.value n k | deletionSigma D n k] :=
      condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
        hP.stronglyMeasurable
        (hj.bdd_mul (hP.mono hm le_rfl).aestronglyMeasurable
          (ae_of_all _ fun ω => (phase_norm (D := D) g u n ω).le)) hj
    rw [he, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with ω hω
    rw [hω, Pi.mul_apply, norm_mul, show ‖P ω‖ = _ from phase_norm g u n ω]
  · rw [meshVariation, meshVariation, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [he, ← integral_const_mul]
    simp only [Pi.mul_apply, norm_mul, P, phase_norm]

variable {M : Model d}

/-- Joint factorization on the original row against the full driving noise,
including the initial empirical mean. -/
theorem driving (T : PhaseTest M.toSamplerData H) (S : RefreshSchedule M)
    (hrev : S.Reversible) (hH : 0 ≤ H) {g : Point d → ℝ} (hg : Measurable g)
    {C : ℝ} (bg : ∀ x, |g x| ≤ C)
    (f : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    {B : ℝ} (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (u : ℝ) :
    Tendsto (fun n => ∫ ω, (T.value n (completed n H) ω - T.centre n) *
      Complex.exp ((u * S.generalDrivingNoise H g f n ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  let D := M.toSamplerData
  have hm n k : Measurable[completedFiltration D n k] (T.weighted g u n k) :=
    (((meshInitialPhase_measurable D hg u n).div_const _).mono
      ((completedFiltration D n).mono (Nat.zero_le k)) le_rfl).mul ((T.adapted n k).sub_const _)
  have hb n k ω : ‖T.weighted g u n k ω‖ ≤ 1 := by
    rw [weighted, norm_mul, phase_norm]
    linarith [T.diff_le n k ω]
  have hd : Tendsto (fun n => meshDrift D n (completed n H) (T.weighted g u n)) atTop (𝓝 0) := by
    unfold D
    simp_rw [fun n => (T.weighted_cost hg u n (completed n H)).1]
    simpa using T.drift.const_mul (1 / 2 : ℝ)
  have hv : Tendsto (fun n => meshVariation D n (completed n H) (T.weighted g u n) /
      Real.sqrt (population n)) atTop (𝓝 0) := by
    unfold D
    simp_rw [fun n => (T.weighted_cost hg u n (completed n H)).2, mul_div_assoc]
    simpa using T.variation.const_mul (1 / 2 : ℝ)
  have h := (mesh_birth_limit S hrev hH _ hm hb (T.weighted_initial hg bg u) hd hv f hf bf u).const_mul
    (2 : ℂ)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only [RefreshSchedule.generalDrivingNoise,weighted,meshInitialPhase]
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_div_assoc u, div_mul_eq_mul_div u]
  ring

end PhaseTest

namespace MeshTest

variable (T : MeshTest D H)

def centre (n : ℕ) := T.coeff n * (∫ x, T.factor n x ∂D.prior)^(n+2)

theorem centre_le (n : ℕ) : ‖T.centre n‖ ≤ 1 := by
  rw [centre,norm_mul,norm_pow]
  refine (mul_le_of_le_one_left (by positivity) (T.coeff_le n)).trans
    (pow_le_one₀ (norm_nonneg _) ?_)
  simpa using norm_integral_le_of_norm_le_const (μ := D.prior) (ae_of_all _ (T.contract n))

theorem diff_le (n k : ℕ) (ω : Noise D n) : ‖T.value n k ω - T.centre n‖ ≤ 2 :=
  (norm_sub_le ..).trans ((add_le_add (T.bound n k ω) (T.centre_le n)).trans_eq (by norm_num))

def phase : PhaseTest D H where
  value := T.value
  adapted := T.adapted
  bound := T.bound
  drift := T.drift
  variation := T.variation
  factor := T.factor
  measurable := T.measurable
  contract := T.contract
  small := T.rare.elim fun _ ha => phase_small_of_rare D ha
  coeff := T.coeff
  coeff_le := T.coeff_le
  initial := T.initial

variable {M : Model d}

/-- Joint factorization on the original row against the full driving noise,
including the initial empirical mean. -/
theorem driving (T : MeshTest M.toSamplerData H) (S : RefreshSchedule M)
    (hrev : S.Reversible) (hH : 0 ≤ H) {g : Point d → ℝ} (hg : Measurable g)
    {C : ℝ} (bg : ∀ x, |g x| ≤ C)
    (f : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    {B : ℝ} (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (u : ℝ) :
    Tendsto (fun n => ∫ ω, (T.value n (completed n H) ω - T.centre n) *
      Complex.exp ((u * S.generalDrivingNoise H g f n ω : ℝ) * Complex.I) ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  exact T.phase.driving S hrev hH hg bg f hf bf u

end MeshTest
end ParticleReview.Shrinking
