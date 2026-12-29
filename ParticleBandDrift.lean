module

public import ParticleBandDriftFreeze
public import ParticleBandDriftRate
import RefreshGaussianRows
import StoppingMeasurability

/-! # Linear prediction on a fixed prefix above the population mesh

Use the original survivor mean, conditional on the fresh deletion
order, and the holding probability at the likelihood peak. Summing the
absolute prediction errors costs little compared with the square root
of the expected initial count. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {m : Point d} {a : ℕ → ℝ}

private theorem drift_step (M : Model d) (m : Point d) (a : ℝ) (n i : ℕ) :
    let μ := runLaw M.toSamplerData n
    let S := RefreshSchedule.gaussian M
    let c := a / remainingWeight n i
    let h := rareHolding M (i / population n) m
    (∫ ω, |bandPrediction M a n ω i - c - h * (S.liveMean n ω i (rankMark M a) - c)| ∂μ) ≤
      (∫ ω, |bandPrediction M a n ω i - bandFrozen M a n ω i| ∂μ) +
      ∫ ω, |bandFrozen M a n ω i - c - h * (S.liveMean n ω i (rankMark M a) - c)| ∂μ := by
  intro μ S c h
  have hm : Measurable (fun ω => S.liveMean n ω i (rankMark M a)) := by
    simp only [S,RefreshSchedule.gaussian_liveMean]
    exact measurable_liveMean _ _ _ (rankMark_measurable M _)
  have hl : Integrable (fun ω => S.liveMean n ω i (rankMark M a)) μ :=
    .of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => abs_liveMean S (rankMark_bound M a) n ω i)
  have hf := bandFrozen_integrable M a n i
  have hi := ((bandPrediction_integrable M a n i).sub hf).abs
  have hj := ((hf.sub (integrable_const c)).sub ((hl.sub (integrable_const c)).const_mul h)).abs
  simp only [Pi.sub_apply] at hi hj
  rw [← integral_add hi hj]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
  refine ae_of_all _ fun ω => ?_
  simp only [Pi.add_apply]
  rw [show bandPrediction M a n ω i - c - h*(S.liveMean n ω i (rankMark M a)-c) =
    bandPrediction M a n ω i - bandFrozen M a n ω i +
      (bandFrozen M a n ω i - c - h*(S.liveMean n ω i (rankMark M a)-c)) by ring]
  exact abs_add_le ..

private theorem drift_scale {A : ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n => A*(1+sqrt (population n)*a n) / sqrt (population n * a n))
      atTop (𝓝 0) := by
  have ht := ((tendsto_sqrt_atTop.comp hs).const_div_atTop A).add (ha.sqrt.const_mul A)
  rw [sqrt_zero,mul_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [Peak.large_cut hs] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have ha' := hn.1
  simp only [Function.comp_apply,sqrt_mul hN.le]
  field_simp
  rw [sq_sqrt ha'.le]

/-- The integrated absolute error of the linearized predictor is
negligible on the scale of the count fluctuation. -/
theorem band_drift (hm : M.V m = 0) (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n => (∑ i ∈ Finset.range (completed n J), ∫ ω,
      |bandPrediction M (a n) n ω i - a n / remainingWeight n i -
        rareHolding M (i / population n) m * ((RefreshSchedule.gaussian M).liveMean n ω i
          (rankMark M (a n)) - a n / remainingWeight n i)| ∂runLaw M.toSamplerData n) /
        sqrt (population n * a n)) atTop (𝓝 0) := by
  obtain ⟨A,_,hA⟩ := band_freeze_error M J ha hs
  obtain ⟨B,hB,hb⟩ := band_frozen_error hm J ha hs
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (sqrt_nonneg _)),?_⟩
  intro η hη
  let ε := (η/2)/(J*B+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : J*B*ε ≤ η/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : (J:ℝ)*B+1 ≠ 0))
  filter_upwards [hA,hb ε he,Peak.large_cut hs,(drift_scale (A := A) ha hs).eventually_lt_const
    (half_pos hη)] with n h₁ h₂ hn h₃
  let N := population n
  let j := completed n J
  have hp : 0 < N := by unfold N population; positivity
  have ha' := hn.1
  have hj : (j:ℝ) ≤ N*J := Nat.floor_le (by positivity)
  have hr : 0 < sqrt (N*a n) := by positivity
  have h : (j:ℝ)*(ε*B*sqrt (a n/N))/sqrt (N*a n) ≤ η/2 := by
    apply le_trans _ he'
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj
      (by positivity : 0 ≤ ε*B*sqrt (a n/N))) hr.le).trans_eq
    rw [sqrt_div ha'.le,sqrt_mul hp.le]
    field_simp
    rw [sq_sqrt hp.le]
    ring
  apply lt_of_le_of_lt _ (show (A*(1+sqrt N*a n)+(j:ℝ)*(ε*B*sqrt (a n/N)))/sqrt (N*a n) < η by
    rw [add_div]
    exact (add_lt_add_of_lt_of_le h₃ h).trans_eq (add_halves η))
  apply div_le_div_of_nonneg_right _ hr.le
  rw [show (j:ℝ)*(ε*B*sqrt (a n/N)) = ∑ _i ∈ Finset.range j, ε*B*sqrt (a n/N) by simp]
  apply le_trans _ (add_le_add h₁ le_rfl)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  exact (drift_step M m (a n) n i).trans (add_le_add le_rfl (h₂ i (Finset.mem_range.mp hi).le))

end ParticleReview.Shrinking
