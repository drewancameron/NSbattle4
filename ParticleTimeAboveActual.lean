module

public import ParticleTimeClosureDefs
public import ParticleTimeBandRescale

/-! # Actual bias and variance of the stopping time above the mesh

For `d ≥ 4b` and `N δ_N → ∞`, on the finer scale
`(N δ_N Z)^(1/2-p) N^p` the bias of the first strict hit about the exact
fluid crossing vanishes and the actual variance converges to a strictly
positive constant.
-/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure

/-- The limiting variance on the finer scale is strictly positive. The
rank term alone is positive in every dimension. -/
theorem above_variance_pos {d : ℕ} (M : Model d) (x : Point d) :
    0 < rareCoefficient M x *
        ((meshPeakCoefficient M x)^2 * timeBandStepConstant (peakExponent M)) +
      (if peakExponent M = 1/2 then 1/M.evidence else 0)^2 * lateVariance M := by
  have hp : 0 < peakExponent M := peakExponent_pos M
  have hc : 0 < timeBandStepConstant (peakExponent M) := by
    unfold timeBandStepConstant
    positivity
  have h1 : 0 < rareCoefficient M x *
      ((meshPeakCoefficient M x)^2 * timeBandStepConstant (peakExponent M)) :=
    mul_pos (rareCoefficient_mem_Ioo M x).1
      (mul_pos (pow_pos (meshPeakCoefficient_pos M x) 2) hc)
  exact add_pos_of_pos_of_nonneg h1 (mul_nonneg (sq_nonneg _) (lateVariance_pos M).le)

/-- Actual bias and variance limits of the first strict hit about the
exact crossing when `N δ_N → ∞`, on the scale `(N δ_N Z)^(1/2-p) N^p`. -/
theorem above_actual {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}
    (hx : M.V x = 0) (h : Regime M δ t)
    (hb : Tendsto (fun n => population n * δ n) atTop atTop) :
    let p := peakExponent M
    let S := fun n => (population n * δ n * M.evidence)^((1:ℝ)/2-p)
    let V := rareCoefficient M x * ((meshPeakCoefficient M x)^2 * timeBandStepConstant p) +
      (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
    let K := fun n => firstHitTime M (δ n) n
    0 < V ∧
    Tendsto (fun n => S n * ((population n)^p *
      (t n - ∫ w, K n w ∂runLaw M.toSamplerData n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (S n)^2 * (((population n)^p)^2 *
      variance (K n) (runLaw M.toSamplerData n))) atTop (𝓝 V) := by
  intro p S V K
  obtain ⟨hδ,hd,ht,hdim⟩ := h
  have hV : 0 < V := above_variance_pos M x
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have ha (n : ℕ) : 0 < S n * (population n)^p := by
    have hN : 0 < population n := by unfold population; positivity
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos (mul_pos hN (hδ n)) hZ) _)
      (Real.rpow_pos_of_pos hN _)
  have hm := (large_rows M hx hδ hd hb ht hdim).2
  have hm' : TimeMoments (runLaw M.toSamplerData)
      (fun n ω => S n * (population n)^p * (t n - K n ω))
      (gaussianReal 0 V.toNNReal) id := by
    have he : (fun n ω => S n * (population n)^p * (t n - K n ω)) =
        fun n ω => (population n * δ n * M.evidence)^((1:ℝ)/2-p) *
          ((population n)^p * (t n - firstHitTime M (δ n) n ω)) := by
      funext n ω
      exact mul_assoc _ _ _
    rw [he]
    exact hm
  obtain ⟨-,-,hmean,-,hvar⟩ := hm'.scale ha
  refine ⟨hV,?_,?_⟩
  · have h0 : ∫ z, id z ∂gaussianReal 0 V.toNNReal = 0 := by
      simp only [id_eq,integral_id_gaussianReal]
    rw [h0] at hmean
    exact hmean.congr fun n => mul_assoc _ _ _
  · have h1 : variance id (gaussianReal 0 V.toNNReal) = V := by
      rw [variance_id_gaussianReal]
      exact Real.coe_toNNReal V hV.le
    rw [h1] at hvar
    refine hvar.congr fun n => ?_
    rw [mul_pow,mul_assoc]

end ParticleReview.Shrinking.TimeClosure
