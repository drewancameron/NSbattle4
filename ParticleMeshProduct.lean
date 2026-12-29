module

public import ParticleMeshProductBase
import all ParticleMeshJointInitial

/-! # Centres of products for disjoint rare marks

A label can activate at most one initial mark. The discrepancy between
the expectation of their product and the product of expectations is the
negative product of their two mean deviations from one. The N-fold power
therefore costs only order 1/N.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking.MeshTest

variable {d : ℕ} {D : SamplerData d} {H : ℝ} (T S : MeshTest D H)

private theorem factor_int (n : ℕ) : Integrable (T.factor n) D.prior :=
  .of_bound (T.measurable n).aestronglyMeasurable 1 (ae_of_all _ (T.contract n))

private theorem factor_mean_le (n : ℕ) : ‖∫ x, T.factor n x ∂D.prior‖ ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := D.prior)
    (ae_of_all _ (T.contract n))

private theorem factor_mean_sub_le (n : ℕ) :
    ‖(∫ x, T.factor n x ∂D.prior) - 1‖ ≤ ∫ x, ‖T.factor n x - 1‖ ∂D.prior := by
  have h := norm_integral_le_integral_norm (μ := D.prior) (fun x => T.factor n x - 1)
  simpa only [integral_sub (T.factor_int n) (integrable_const _),integral_const,probReal_univ,
    one_smul] using h

variable (h : Tendsto (fun n => ∑ k ∈ Finset.range (completed n H), ∫ ω,
    ‖(T.value n (k+1) - T.value n k) ω‖ * ‖(S.value n (k+1) - S.value n k) ω‖
      ∂runLaw D n) atTop (𝓝 0))

@[simp] theorem mul_value (n k : ℕ) (ω : Noise D n) :
    (T.mul S h).value n k ω = T.value n k ω * S.value n k ω := rfl

@[simp] theorem mul_factor (n : ℕ) (x : Point d) :
    (T.mul S h).factor n x = T.factor n x * S.factor n x := rfl

@[simp] theorem mul_coeff (n : ℕ) : (T.mul S h).coeff n = T.coeff n * S.coeff n := rfl

theorem centre_mul_le (n : ℕ) (hd : ∀ x, T.factor n x = 1 ∨ S.factor n x = 1) :
    ‖(T.mul S h).centre n - T.centre n * S.centre n‖ ≤
      population n * ((∫ x, ‖T.factor n x - 1‖ ∂D.prior) *
        (∫ x, ‖S.factor n x - 1‖ ∂D.prior)) := by
  let p := ∫ x, T.factor n x ∂D.prior
  let q := ∫ x, S.factor n x ∂D.prior
  let r := ∫ x, (T.mul S h).factor n x ∂D.prior
  have hr : r = p + q - 1 := by
    have he (x : Point d) : (T.mul S h).factor n x = T.factor n x + S.factor n x - 1 := by
      rw [mul_factor]
      rcases hd x with ha|ha <;> simp [ha]
    unfold r
    simp_rw [he]
    have hi : Integrable (fun x => T.factor n x + S.factor n x) D.prior :=
      (T.factor_int n).add (S.factor_int n)
    rw [integral_sub hi (integrable_const _),integral_add (T.factor_int n) (S.factor_int n),
      integral_const,probReal_univ,one_smul]
  have hpq : ‖p * q‖ ≤ 1 := contract_mul (T.factor_mean_le n) (S.factor_mean_le n)
  have he : (T.mul S h).centre n - T.centre n * S.centre n =
      (T.mul S h).coeff n * (r^(n+2) - (p*q)^(n+2)) := by
    simp only [centre,mul_coeff,r,p,q,mul_pow]; ring
  rw [he,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ((T.mul S h).coeff_le n)).trans
    ((diff_pow_le ((T.mul S h).factor_mean_le n) hpq (n+2)).trans ?_)
  change (↑(n+2 : ℕ) : ℝ) * ‖r - p*q‖ ≤ _
  rw [show (↑(n+2 : ℕ) : ℝ) = population n by simp [population],
    show r - p*q = -((p-1)*(q-1)) by rw [hr]; ring, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (T.factor_mean_sub_le n) (S.factor_mean_sub_le n)
    (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)) (by unfold population; positivity)

theorem centre_mul (hd : ∀ᶠ n in atTop, ∀ x, T.factor n x = 1 ∨ S.factor n x = 1) :
    Tendsto (fun n => (T.mul S h).centre n - T.centre n * S.centre n) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := T.rare
  obtain ⟨B,hB⟩ := S.rare
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (hN.const_div_atTop (A*B))
  filter_upwards [hA,hB,hd] with n hn hn' hdis
  have hp : 0 < population n := by unfold population; positivity
  have hi : 0 ≤ population n * (∫ x, ‖T.factor n x - 1‖ ∂D.prior) :=
    mul_nonneg hp.le (integral_nonneg fun _ => norm_nonneg _)
  have hj : 0 ≤ population n * (∫ x, ‖S.factor n x - 1‖ ∂D.prior) :=
    mul_nonneg hp.le (integral_nonneg fun _ => norm_nonneg _)
  refine (T.centre_mul_le S h n hdis).trans ((le_div_iff₀ hp).mpr ?_)
  exact (le_of_eq (by ring : _ = (population n * (∫ x, ‖T.factor n x - 1‖ ∂D.prior)) *
    (population n * (∫ x, ‖S.factor n x - 1‖ ∂D.prior)))).trans (mul_le_mul hn hn' hj (hi.trans hn))

end ParticleReview.Shrinking.MeshTest
