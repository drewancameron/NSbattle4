module

public import ParticleMeshJointTest
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Products of evolving tests on the same row

The first-order terms of the discrete product rule take the old value
of the other factor. They are predictable at deletion. Only the mixed
term costs a new sum of absolute moments.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking.MeshTest

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {m : MeasurableSpace Ω}

private theorem drift_add {X Y : Ω → ℂ} (hx : Integrable X μ) (hy : Integrable Y μ) :
    (∫ ω, ‖μ[X + Y | m] ω‖ ∂μ) ≤
      (∫ ω, ‖μ[X | m] ω‖ ∂μ) + ∫ ω, ‖μ[Y | m] ω‖ ∂μ := by
  have hi : Integrable (fun ω => ‖μ[X | m] ω‖) μ := integrable_condExp.norm
  have hj : Integrable (fun ω => ‖μ[Y | m] ω‖) μ := integrable_condExp.norm
  rw [← integral_add hi hj]
  refine integral_mono_ae integrable_condExp.norm (hi.add hj) ?_
  filter_upwards [condExp_add hx hy m] with ω h
  rw [h,Pi.add_apply]
  exact norm_add_le ..

private theorem drift_predictable (hm : m ≤ mΩ) {X A : Ω → ℂ}
    (hx : Integrable X μ) (ha : Measurable[m] A) (ba : ∀ ω, ‖A ω‖ ≤ 1) :
    Integrable (A * X) μ ∧
    (∫ ω, ‖μ[A * X | m] ω‖ ∂μ) ≤ (∫ ω, ‖μ[X | m] ω‖ ∂μ) := by
  have hi : Integrable (A * X) μ :=
    hx.bdd_mul (ha.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ ba)
  have he : μ[A * X | m] =ᵐ[μ] A * μ[X | m] :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      ha.stronglyMeasurable hi hx
  refine ⟨hi,integral_mono_ae integrable_condExp.norm integrable_condExp.norm ?_⟩
  filter_upwards [he] with ω hw
  rw [hw, Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ba ω)

theorem contract_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

private theorem sub_mul_le {a b c d : ℂ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c*b) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul,norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hb)
    (mul_le_of_le_one_left (norm_nonneg _) hc)

end

variable {d : ℕ} {D : SamplerData d} {H : ℝ} (T S : MeshTest D H)

private theorem integrable_value (n k : ℕ) : Integrable (T.value n k) (runLaw D n) :=
  .of_bound ((T.adapted n k).mono ((completedFiltration D n).le k) le_rfl).aestronglyMeasurable
    1 (ae_of_all _ (T.bound n k))

private theorem integrable_factor (n : ℕ) : Integrable (T.factor n) D.prior :=
  .of_bound (T.measurable n).aestronglyMeasurable 1 (ae_of_all _ (T.contract n))

theorem mul_drift_le (n K : ℕ) :
    meshDrift D n K (fun k => T.value n k * S.value n k) ≤
      meshDrift D n K (T.value n) + meshDrift D n K (S.value n) +
        ∑ k ∈ Finset.range K, ∫ ω, ‖(T.value n (k+1) - T.value n k) ω‖ *
          ‖(S.value n (k+1) - S.value n k) ω‖ ∂runLaw D n := by
  unfold meshDrift
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  let μ := runLaw D n
  let X := T.value n (k+1) - T.value n k
  let Y := S.value n (k+1) - S.value n k
  have hm := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hx : Integrable X μ := (T.integrable_value n _).sub (T.integrable_value n _)
  have hy : Integrable Y μ := (S.integrable_value n _).sub (S.integrable_value n _)
  obtain ⟨hi,hu⟩ := drift_predictable hm hx
    ((S.adapted n k).mono (completed_le_deletionSigma D n k) le_rfl) (S.bound n k)
  obtain ⟨hj,hv⟩ := drift_predictable hm hy
    ((T.adapted n k).mono (completed_le_deletionSigma D n k) le_rfl) (T.bound n k)
  have hxy : Integrable (X * Y) μ :=
    hy.bdd_mul hx.aestronglyMeasurable (c := 2) (ae_of_all _ fun ω =>
      (norm_sub_le ..).trans ((add_le_add (T.bound n (k+1) ω) (T.bound n k ω)).trans_eq
        (by norm_num)))
  rw [show T.value n (k+1) * S.value n (k+1) - T.value n k * S.value n k =
    S.value n k * X + T.value n k * Y + X * Y by unfold X Y; ring]
  refine (drift_add (hi.add hj) hxy).trans
    (add_le_add ((drift_add hi hj).trans (add_le_add hu hv)) ?_)
  simpa only [Pi.mul_apply,norm_mul] using
    (integral_norm_condExp_le (μ := μ) (m := deletionSigma D n k) (X * Y))

theorem mul_variation_le (n K : ℕ) :
    meshVariation D n K (fun k => T.value n k * S.value n k) ≤
      meshVariation D n K (T.value n) + meshVariation D n K (S.value n) := by
  unfold meshVariation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hi j : Integrable (T.value n j * S.value n j) (runLaw D n) :=
    (S.integrable_value n j).bdd_mul (T.integrable_value n j).aestronglyMeasurable
      (ae_of_all _ (T.bound n j))
  have hx := ((T.integrable_value n (k+1)).sub (T.integrable_value n k)).norm
  have hy := ((S.integrable_value n (k+1)).sub (S.integrable_value n k)).norm
  rw [← integral_add hx hy]
  refine integral_mono ((hi _).sub (hi _)).norm (hx.add hy) ?_
  intro ω
  exact sub_mul_le (S.bound n (k+1) ω) (T.bound n k ω)

theorem mul_rare :
    ∃ A : ℝ, ∀ᶠ n in atTop, population n *
      (∫ x, ‖T.factor n x * S.factor n x - 1‖ ∂D.prior) ≤ A := by
  obtain ⟨A,hA⟩ := T.rare
  obtain ⟨B,hB⟩ := S.rare
  refine ⟨A+B,?_⟩
  filter_upwards [hA,hB] with n hn hn'
  have ht := T.integrable_factor n
  have hs := S.integrable_factor n
  have hi : Integrable (fun x => T.factor n x * S.factor n x) D.prior :=
    hs.bdd_mul ht.aestronglyMeasurable (ae_of_all _ (T.contract n))
  have hx : Integrable (fun x => ‖T.factor n x - 1‖) D.prior := (ht.sub (integrable_const _)).norm
  have hy : Integrable (fun x => ‖S.factor n x - 1‖) D.prior := (hs.sub (integrable_const _)).norm
  refine le_trans ?_ (add_le_add hn hn')
  rw [← mul_add, ← integral_add hx hy]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (hi.sub (integrable_const _)).norm (hx.add hy) ?_) (by unfold population; positivity)
  intro x
  simpa only [one_mul,Pi.sub_apply,Pi.add_apply] using
    (sub_mul_le (a := T.factor n x) (d := 1) (S.contract n x) (norm_one (α := ℂ)).le)

/-- Combine two tests without separating their driving rows. -/
def mul (h : Tendsto (fun n => ∑ k ∈ Finset.range (completed n H), ∫ ω,
    ‖(T.value n (k+1) - T.value n k) ω‖ * ‖(S.value n (k+1) - S.value n k) ω‖
      ∂runLaw D n) atTop (𝓝 0)) : MeshTest D H where
  value n k := T.value n k * S.value n k
  adapted n k := (T.adapted n k).mul (S.adapted n k)
  bound n k ω := contract_mul (T.bound n k ω) (S.bound n k ω)
  drift := by
    have hh := (T.drift.add S.drift).add h
    rw [zero_add,zero_add] at hh
    exact squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      norm_nonneg _) (fun n => T.mul_drift_le S n _) hh
  variation := by
    have hh := T.variation.add S.variation
    rw [zero_add] at hh
    refine squeeze_zero (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => norm_nonneg _) (Real.sqrt_nonneg _)) (fun n => ?_) hh
    rw [← add_div]
    exact div_le_div_of_nonneg_right (T.mul_variation_le S n _) (Real.sqrt_nonneg _)
  factor n x := T.factor n x * S.factor n x
  measurable n := (T.measurable n).mul (S.measurable n)
  contract n x := contract_mul (T.contract n x) (S.contract n x)
  rare := T.mul_rare S
  coeff n := T.coeff n * S.coeff n
  coeff_le n := contract_mul (T.coeff_le n) (S.coeff_le n)
  initial n ω := by
    rw [Pi.mul_apply,T.initial,S.initial,Finset.prod_mul_distrib]
    ring

end ParticleReview.Shrinking.MeshTest
