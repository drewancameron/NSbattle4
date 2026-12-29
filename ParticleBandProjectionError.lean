module

public import ParticleBandProjectionCost
import all ParticleBandProjectionCost

/-! # Conditional variance approximation for finite strict-cut projections

On a fixed prefix the product of the two predictors is negligible in
summed L¹ relative to Na. Keep one predictor in this estimate, so even
arbitrarily slowly diverging Na suffices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {x : Point d} {a : ℕ → ℝ}

/-- The difference between the exact covariance given the fresh deletion
order and the common leading term for a single pair. -/
def bandPairError (v w b : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) :=
  bandPrediction M (min (v * b) (w * b)) n ω k -
    bandPrediction M (v * b) n ω k * bandPrediction M (w * b) n ω k -
      min v w * (b / remainingWeight n k)

private theorem pair_integrable (v w b : ℝ) (n k : ℕ) :
    Integrable (bandPairError M v w b n k) (runLaw M.toSamplerData n) :=
  (integrable_condExp.congr (band_birth_cov M (v*b) (w*b) n k)).sub (integrable_const _)

private theorem product_bound {p q t B : ℝ} (hq : |q| ≤ 1) (ht : |t| ≤ B) :
    |p*q| ≤ |p-t| + B * |q| := by
  rw [show p*q = (p-t)*q + t*q by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hq)
    (mul_le_mul_of_nonneg_right ht (abs_nonneg _))

private theorem pair_bound {v b : ℝ} (w : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ b)
    {n k J : ℕ} (hk : k ∈ Finset.range (completed n J)) :
    let μ := runLaw M.toSamplerData n
    let E := fun z => ∫ ω,
      |bandPrediction M (z * b) n ω k - z * b / remainingWeight n k| ∂μ
    (∫ ω, |bandPairError M v w b n k ω| ∂μ) ≤ E (min v w) + E v +
      b / r J * ∫ ω, |bandPrediction M (w*b) n ω k| ∂μ := by
  intro μ E
  let P z ω := bandPrediction M (z*b) n ω k
  let g z ω := |P z ω - z*b / remainingWeight n k|
  have hi z : Integrable (g z) μ := ((bandPrediction_integrable M _ n k).sub (integrable_const _)).abs
  have hiw : Integrable (fun ω => b / r J * |P w ω|) μ :=
    (bandPrediction_integrable M _ n k).abs.const_mul _
  calc
    _ ≤ ∫ ω, (g (min v w) ω + g v ω + b / r J * |P w ω|) ∂μ := by
      refine integral_mono (pair_integrable M v w b n k).abs
        (((hi _).add (hi _)).add hiw) fun ω => ?_
      have hq : |P w ω| ≤ 1 :=
        (RefreshSchedule.gaussian M).abs_survivorRefreshMean_le _ _ (rankMark_bound M _)
      have he : bandPairError M v w b n k ω =
          (P (min v w) ω - min v w * b / remainingWeight n k) - P v ω * P w ω := by
        unfold bandPairError P
        rw [← mul_div_assoc,min_mul_of_nonneg _ _ hb,sub_right_comm]
      change |bandPairError M v w b n k ω| ≤ g (min v w) ω + g v ω + b / r J * |P w ω|
      rw [he,add_assoc]
      exact (abs_sub ..).trans (add_le_add le_rfl (product_bound hq (scaled_le hv hb hk)))
    _ = _ := by
      have iE : Integrable (fun ω => g (min v w) ω + g v ω) μ := (hi _).add (hi _)
      rw [integral_add iE hiw,integral_add (hi _) (hi _),integral_const_mul]

/-- Pairwise comparison with the minimum kernel in summed mean absolute error. -/
theorem band_pair_error (hx : M.V x = 0) (J : ℕ) {v w : ℝ}
    (hv : v ∈ Ioc (0:ℝ) 1) (hw : w ∈ Ioc (0:ℝ) 1)
    (ha : Tendsto a atTop (𝓝 0)) (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n J), ∫ ω,
      |bandPairError M v w (a n) n k ω| ∂runLaw M.toSamplerData n) /
        (population n * a n)) atTop (𝓝 0) := by
  have hm := band_scaled_predict_error M hx J (lt_min hv.1 hw.1) ha hs
  have hv' := band_scaled_predict_error M hx J hv.1 ha hs
  have he := (hm.add hv').add ((ha.div_const (r J)).mul_const (1 + J / r J))
  simp only [zero_div,zero_mul,zero_add] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) hn.le
  filter_upwards [hs.eventually_gt_atTop 0,band_prediction_cost M hx J hw ha hs] with n hn hc
  have hb := (pos_of_mul_pos_right hn (by unfold population; positivity)).le
  have hi := Finset.sum_le_sum (s := Finset.range (completed n J))
    (fun k hk => pair_bound M w hv hb (n := n) hk)
  dsimp only at hi
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum] at hi
  apply (div_le_div_of_nonneg_right (hi.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hc (div_nonneg hb (exp_nonneg _))))) hn.le).trans_eq
  rw [add_div,add_div,← mul_assoc (a n / r J),mul_div_cancel_right₀ _ hn.ne']

/-- Conditional second moments on each birth of the fixed prefix. The
proxy uses the pre-birth remaining weight. The external response
coefficient, when applied, is evaluated at k+1. -/
theorem band_projected_error (u w : Fin m → ℝ) (hx : M.V x = 0) (J : ℕ)
    (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n =>
      let μ := runLaw M.toSamplerData n
      let X := bandProjectedBirth M u w (a n) n
      (∑ k ∈ Finset.range (completed n J), ∫ ω,
        |μ[X k * X k | deletionSigma M.toSamplerData n k] ω -
          bandProjectedVar u w * (a n / remainingWeight n k)| ∂μ) /
        (population n * a n)) atTop (𝓝 0) := by
  let W (p : Fin m × Fin m) := w p.1 * w p.2
  let Y n (p : Fin m × Fin m) := bandPairError M (u p.1) (u p.2) (a n) n
  have he := tendsto_finsetSum Finset.univ fun p : Fin m × Fin m => fun _ =>
    (band_pair_error M hx J (hu p.1) (hu p.2) ha hs).const_mul |W p|
  simp only [mul_zero,Finset.sum_const_zero] at he
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) hn.le
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  let μ := runLaw M.toSamplerData n
  let X := bandProjectedBirth M u w (a n) n
  let G k ω := μ[X k * X k | deletionSigma M.toSamplerData n k] ω -
    bandProjectedVar u w * (a n / remainingWeight n k)
  have hG (k) : G k =ᵐ[μ] fun ω => ∑ p, W p * Y n p k ω := by
    filter_upwards [bandProjectedBirth_sq M u w (a n) n k] with ω hω
    unfold G X
    rw [hω,Fintype.sum_prod_type]
    simp only [bandProjectedVar,Finset.sum_mul,← Finset.sum_sub_distrib,W,Y,bandPairError]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi p k : Integrable (Y n p k) μ := pair_integrable M _ _ _ _ _
  apply (div_le_div_of_nonneg_right
    (band_projection_cost M (K := completed n J) W (Y n) hi hG) hn.le).trans_eq
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun p _ => mul_div_assoc _ _ _

end ParticleReview.Shrinking
