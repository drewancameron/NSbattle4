module

public import ParticleBandProjection
public import ParticleBandPredictGap
import ParticleLateUniform

/-! # First absolute moments at proportional cuts

The fixed-prefix prediction error is small when normalized by the
common expected count Na. This controls the absolute variation of
the projected innovations without estimating it by a square root.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {x : Point d} {a : ℕ → ℝ}

/-- On a finite row, sum the coordinate costs with absolute weights. -/
theorem band_projection_cost {ι : Type*} [Fintype ι] {n K : ℕ}
    (w : ι → ℝ) (Y : ι → ℕ → Noise M.toSamplerData n → ℝ)
    (hY : ∀ i k, Integrable (Y i k) (runLaw M.toSamplerData n))
    {X : ℕ → Noise M.toSamplerData n → ℝ}
    (he : ∀ k, X k =ᵐ[runLaw M.toSamplerData n] fun ω => ∑ i, w i * Y i k ω) :
    (∑ k ∈ Finset.range K, ∫ ω, |X k ω| ∂runLaw M.toSamplerData n) ≤
      ∑ i, |w i| * ∑ k ∈ Finset.range K, ∫ ω, |Y i k ω| ∂runLaw M.toSamplerData n := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hi i (_ : i ∈ Finset.univ) : Integrable (fun ω => |w i| * |Y i k ω|)
      (runLaw M.toSamplerData n) := (hY i k).abs.const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hi]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (integrable_finsetSum _ hi) ?_
  filter_upwards [he k] with ω hω
  rw [hω]
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => w i * Y i k ω) Finset.univ

/-- The same denominator Na works at every fixed positive fraction of a. -/
theorem band_scaled_predict_error (hx : M.V x = 0) (J : ℕ) {v : ℝ} (hv : 0 < v)
    (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n J), ∫ ω,
      |bandPrediction M (v * a n) n ω k - v * a n / remainingWeight n k|
        ∂runLaw M.toSamplerData n) / (population n * a n)) atTop (𝓝 0) := by
  have ha' : Tendsto (fun n => v * a n) atTop (𝓝 0) := by simpa using ha.const_mul v
  have hs' : Tendsto (fun n => population n * (v * a n)) atTop atTop :=
    (hs.const_mul_atTop hv).congr fun _ => mul_left_comm ..
  have he := (band_predict_error M hx J ha' hs').const_mul v
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  rw [mul_left_comm (population n) v,← mul_div_assoc,mul_div_mul_left _ _ hv.ne']

private theorem scaled_le {v b : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (hb : 0 ≤ b)
    {n k J : ℕ} (hk : k ∈ Finset.range (completed n J)) :
    |v * b / remainingWeight n k| ≤ b / r J := by
  have hr : 0 < r J := exp_pos _
  have h := (remainingWeight_integer n J).symm.le.trans
    (Small.weight_anti n (Finset.mem_range.mp hk).le)
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hv.1.le hb) (hr.le.trans h))]
  exact div_le_div₀ hb (mul_le_of_le_one_left hb hv.2) hr h

/-- Expected total absolute size of a predictor over the first J sweeps. -/
theorem band_prediction_cost (hx : M.V x = 0) (J : ℕ) {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1)
    (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∀ᶠ n in atTop, (∑ k ∈ Finset.range (completed n J), ∫ ω,
      |bandPrediction M (v * a n) n ω k| ∂runLaw M.toSamplerData n) ≤
        (1 + J / r J) * (population n * a n) := by
  filter_upwards [(band_scaled_predict_error M hx J hv.1 ha hs).eventually_le_const zero_lt_one,
    hs.eventually_gt_atTop 0] with n he hn
  have hp : 0 < population n := by unfold population; positivity
  have hb := (pos_of_mul_pos_right hn hp.le).le
  have hr : 0 < r J := exp_pos _
  have hsum := Finset.sum_le_sum (s := Finset.range (completed n J)) (fun k hk =>
    show (∫ ω, |bandPrediction M (v * a n) n ω k| ∂runLaw M.toSamplerData n) ≤
      (∫ ω, |bandPrediction M (v * a n) n ω k - v * a n / remainingWeight n k|
        ∂runLaw M.toSamplerData n) + a n / r J from by
      have hi : Integrable (fun ω =>
          |bandPrediction M (v * a n) n ω k - v * a n / remainingWeight n k|)
          (runLaw M.toSamplerData n) := ((bandPrediction_integrable M _ _ _).sub
            (integrable_const _)).abs
      rw [← show (∫ _ : Noise M.toSamplerData n, a n / r J ∂runLaw M.toSamplerData n) =
        a n / r J by simp,← integral_add hi (integrable_const _)]
      refine integral_mono (bandPrediction_integrable M _ _ _).abs
        (hi.add (integrable_const _)) fun ω => ?_
      exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (bandPrediction M (v * a n) n ω k)
        (v * a n / remainingWeight n k))).trans (add_le_add le_rfl (scaled_le hv hb hk)))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have hc : (completed n J : ℝ) ≤ population n * J := Nat.floor_le (by positivity)
  rw [add_mul]
  refine hsum.trans (add_le_add ((div_le_iff₀ hn).mp he) ?_)
  exact (mul_le_mul_of_nonneg_right hc (div_nonneg hb hr.le)).trans_eq (by ring)

private theorem birth_abs (b : ℝ) (n k : ℕ) :
    (∫ ω, |(RefreshSchedule.gaussian M).birthInnovation n k (rankMark M b) ω|
      ∂runLaw M.toSamplerData n) ≤
        2 * ∫ ω, |bandPrediction M b n ω k| ∂runLaw M.toSamplerData n := by
  let S := RefreshSchedule.gaussian M
  let f := rankMark M b
  let μ := runLaw M.toSamplerData n
  let X ω := f (S.birth n ω (k+1))
  let P ω := bandPrediction M b n ω k
  have hi : Integrable X μ :=
    (S.borelBirthLaw n k f (rankMark_measurable M b) ⟨1,rankMark_bound M _⟩).2.1
  have hp : Integrable P μ := bandPrediction_integrable M b n k
  have he : (∫ ω, X ω ∂μ) = ∫ ω, P ω ∂μ := by
    have h := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
      ((completedFiltration M.toSamplerData n).le _)
    exact (integral_condExp h).symm.trans
      (integral_congr_ae (S.condExp_birth n k f (rankMark_measurable M b) ⟨1,rankMark_bound M _⟩))
  calc
    _ ≤ ∫ ω, X ω + |P ω| ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hp.abs)
        (ae_of_all _ fun ω => ?_)
      have h : 0 ≤ X ω := by unfold X f rankMark cutTest; split <;> simp
      exact (abs_sub (X ω) (P ω)).trans_eq (by rw [abs_of_nonneg h])
    _ ≤ _ := by
      rw [integral_add hi hp.abs,he,two_mul]
      exact add_le_add (integral_mono hp hp.abs fun _ => le_abs_self _) le_rfl

/-- Summed absolute innovations in any fixed projection cost O(Na). -/
theorem band_projected_abs (u w : Fin m → ℝ) (hx : M.V x = 0) (J : ℕ)
    (hu : ∀ i, u i ∈ Ioc (0:ℝ) 1) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∃ B : ℝ, ∀ᶠ n in atTop, (∑ k ∈ Finset.range (completed n J), ∫ ω,
      |bandProjectedBirth M u w (a n) n k ω| ∂runLaw M.toSamplerData n) ≤
        B * (population n * a n) := by
  refine ⟨(∑ i, |w i| * (2 * (1 + J / r J))), ?_⟩
  filter_upwards [eventually_all.mpr fun i => band_prediction_cost M hx J (hu i) ha hs] with n hn
  let S := RefreshSchedule.gaussian M
  let Y i k := S.birthInnovation n k (rankMark M (u i * a n))
  have hi i k : Integrable (Y i k) (runLaw M.toSamplerData n) :=
    S.integrable_birthInnovation n k _ (rankMark_measurable M _) ⟨1,rankMark_bound M _⟩
  rw [Finset.sum_mul]
  refine (band_projection_cost M w Y hi (fun _ => EventuallyEq.rfl)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc,mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (Finset.sum_le_sum (s := Finset.range (completed n J)) (fun k _ =>
    birth_abs M (u i * a n) n k)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hn i) zero_le_two

end ParticleReview.Shrinking
