module

public import BirthNoiseLimit
import all SourceBernstein

/-! # A one-sided exponential bound on a deterministic block of births

Only the lower tail of the unit-cut innovation is needed for strict
inversion. The completed-event filtration includes the whole history of
ties. The bound depends on the block length and is uniform in its start.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Moderate
variable {d : ℕ} (D : SamplerData d) {f : Point d → ℝ} {θ : ℝ}

private theorem step_exp (hθ : 0 ≤ θ) (hs : θ ≤ 1/4) {x : ℝ} (hx : |x| ≤ 2 * 1) :
    exp (-(θ*x)) ≤ exp (4*θ^2) - θ*x := by
  have h : |-(θ*x)| ≤ 1/2 := by
    rw [abs_neg,abs_mul,abs_of_nonneg hθ]
    exact (mul_le_mul hs hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)).trans (by norm_num)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hsq
  have he := exp_le_bernstein_quadratic h (by norm_num)
  rw [neg_sq,mul_pow] at he
  linarith only [he,mul_le_mul_of_nonneg_left hsq (sq_nonneg θ),add_one_le_exp (4*θ^2)]

private theorem birth_block_mgf (n : ℕ) {j k : ℕ} (hjk : j ≤ k)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hθ : 0 ≤ θ) (hs : θ ≤ 1/4) :
    let S := birthNoiseSum D n f
    let Z := fun ω => exp (θ * (S j ω - S k ω))
    Integrable Z (runLaw D n) ∧ (∫ ω, Z ω ∂runLaw D n) ≤ exp (4*θ^2*((k:ℝ)-j)) := by
  let μ := runLaw D n
  let F := completedFiltration D n
  let S := birthNoiseSum D n f
  let Z := fun k ω => exp (θ * (S j ω - S k ω))
  let Y := fun k => birthInnovation D n k f
  have hS := martingale_birthNoiseSum D n f hf ⟨1,bf⟩
  have hm (k : ℕ) (hk : j ≤ k) : Measurable[F k] (Z k) :=
    ((((hS.stronglyAdapted j).measurable.mono (F.mono hk) le_rfl).sub
      (hS.stronglyAdapted k).measurable).const_mul _).exp
  have hy (k ω) : |Y k ω| ≤ 2*1 := abs_birthInnovation_le D n k f bf ω
  have hb (k : ℕ) (ω) : |S k ω| ≤ k * (2*1:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range k) fun i _ => hy i ω
  have hz (k) (ω) : |Z k ω| ≤ exp (θ * (j * (2*1:ℝ) + k * (2*1:ℝ))) := by
    unfold Z
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((abs_sub ..).trans (add_le_add (hb j ω) (hb k ω)))) hθ
  have hi (k) (hk : j ≤ k) : Integrable (Z k) μ :=
    Integrable.of_bound ((hm k hk).mono (F.le k) le_rfl).aestronglyMeasurable _
      (ae_of_all _ (hz k))
  refine ⟨hi k hjk,?_⟩
  change (∫ ω, Z k ω ∂μ) ≤ _
  induction k, hjk using Nat.le_induction with
  | base => simp [Z]
  | succ k hk ih =>
    have hiY : Integrable (Y k) μ := integrable_birthInnovation D n k f hf ⟨1,bf⟩
    have hiZY : Integrable (Z k * Y k) μ := hiY.bdd_mul
      ((hm k hk).mono (F.le k) le_rfl).aestronglyMeasurable (ae_of_all _ (hz k))
    have hzero : (∫ ω, (Z k * Y k) ω ∂μ) = 0 := by
      rw [← integral_condExp (F.le k)]
      have he : μ[Z k * Y k | F k] =ᵐ[μ] 0 := by
        refine (condExp_mul_of_stronglyMeasurable_left
          (hm k hk).stronglyMeasurable hiZY hiY).trans ?_
        filter_upwards [condExp_birthInnovation_completed D n k f hf ⟨1,bf⟩] with ω hω
        exact mul_eq_zero_of_right _ hω
      exact (integral_congr_ae he).trans (by simp)
    have step (ω) : Z (k+1) ω ≤ exp (4*θ^2) * Z k ω - θ * (Z k * Y k) ω := by
      have he : Z (k+1) ω = Z k ω * exp (-(θ*Y k ω)) := by
        rw [← exp_add]
        simp only [Z,S,Y,birthNoiseSum,Finset.sum_range_succ]
        congr 1
        ring
      rw [he,Pi.mul_apply]
      exact (mul_le_mul_of_nonneg_left (step_exp hθ hs (hy k ω))
        (show 0 ≤ Z k ω from (exp_pos _).le)).trans_eq (by ring)
    refine (integral_mono (hi (k+1) (hk.trans k.le_succ))
      (((hi k hk).const_mul (exp (4*θ^2))).sub (hiZY.const_mul θ)) step).trans ?_
    change (∫ ω, exp (4*θ^2) * Z k ω - θ * (Z k * Y k) ω ∂μ) ≤ _
    rw [integral_sub ((hi k hk).const_mul _) (hiZY.const_mul _),
      integral_const_mul,integral_const_mul,hzero,mul_zero,sub_zero]
    refine (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans_eq ?_
    rw [← exp_add,Nat.cast_succ]
    congr 1
    ring

theorem birth_block_tail (n : ℕ) {j k : ℕ} (hjk : j ≤ k)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (hθ : 0 ≤ θ) (hs : θ ≤ 1/4) (x : ℝ) :
    (runLaw D n).real {ω | x ≤ birthNoiseSum D n f j ω - birthNoiseSum D n f k ω} ≤
      exp (4*θ^2*((k:ℝ)-j) - θ*x) := by
  obtain ⟨hi,hm⟩ := birth_block_mgf D n hjk hf bf hθ hs
  rw [exp_sub,le_div_iff₀' (exp_pos _)]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ =>
    (exp_pos _).le) hi (exp (θ*x))).trans hm)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact measureReal_mono fun _ hω => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)

end ParticleReview.Moderate
