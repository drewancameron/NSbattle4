module

public import ParticleBandLayerTail
public import ParticleBandMoments
import ParticleLateCriticalRegion
import StoppingMeasurability

/-! # Moving deterministic layers in quadratic mean

For an offset that can diverge, compare to the positive part on the
same row before squaring. The offset then drops out of the error bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem bandWeightError_measurable (δ t : ℕ → ℝ) (n : ℕ) :
    Measurable (bandWeightError M δ t n) :=
  ((continuous_abs.measurable.comp (((measurable_of_countable (remainingWeight n)).comp
    (measurable_stopIndex M.toSamplerData n (δ n))).sub_const _)).div_const _)

theorem bandWeightError_bound (δ t : ℕ → ℝ) (n : ℕ) :
    ∃ B : ℝ, ∀ ω, |bandWeightError M δ t n ω| ≤ B := by
  refine ⟨(1 + |r (t n)|) / bandWidth n (t n), fun ω => ?_⟩
  have hv (i) : 0 < remainingWeight n i := exp_pos _
  rw [bandWeightError,abs_div,abs_abs,abs_of_pos (bandWidth_pos ..)]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans
    (add_le_add ((abs_of_pos (hv _)).le.trans (Small.weight_one ..)) le_rfl)) (bandWidth_pos ..).le

/-- The loss of two in the positive-part comparison becomes a factor
of eight on the squared weight error, with no dependence on the offset. -/
theorem bandLayer_agreement_sq (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (D : ℝ) :
    (bandLayer M δ t n ω D - max 0 (bandMax M δ t n ω - D))^2 ≤
      8 * bandWeightError M δ t n ω ^ 2 +
      2 * (bandAt M δ t n ω D - bandMax M δ t n ω)^2 := by
  let H := bandAt M δ t n ω D
  let Q := bandMax M δ t n ω
  let W := bandWeightError M δ t n ω
  have hmax : |max 0 (H-D) - max 0 (Q-D)| ≤ |H-Q| := by
    have h := abs_max_sub_max_le_abs (H-D) (Q-D) 0
    rwa [max_comm,max_comm (Q-D),sub_sub_sub_cancel_right] at h
  have he : |bandLayer M δ t n ω D - max 0 (Q-D)| ≤ 2 * W + |H-Q| :=
    (abs_sub_le _ (max 0 (H-D)) _).trans (add_le_add (bandLayer_error ..) hmax)
  refine (sq_le_sq.mpr (he.trans (le_abs_self _))).trans ?_
  change (2 * W + |H-Q|)^2 ≤ 8 * W^2 + 2 * (H-Q)^2
  nlinarith only [sq_nonneg (2 * W - |H-Q|),sq_abs (H-Q)]

variable {x : Point d} (hx : M.V x = 0)
variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

/-- The stopped weight error in units of the crossing width vanishes in L². -/
theorem gaussian_band_weight_second :
    Tendsto (fun n => ∫ ω, bandWeightError M δ t n ω ^ 2 ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  have hp (n ω) : |bandWeightError M δ t n ω| = bandWeightError M δ t n ω :=
    abs_of_nonneg (div_nonneg (abs_nonneg _) (bandWidth_pos ..).le)
  obtain ⟨C,_,h⟩ := band_weight_cubic M hδ hd hbig ht
  refine band_second_zero (bandWeightError_measurable M δ t)
    ?_ (bandWeightError_bound M δ t) (C := C) ?_
  · intro ε he
    simp only [hp]
    simp only [bandWeightError,le_div_iff₀ (bandWidth_pos _ _)]
    exact band_weight_all M hδ hd ht he
  · simpa only [hp] using h

omit hδ hd hbig ht in
private theorem band_memLp {A : Type*} [MeasurableSpace A] {P : Measure A}
    [IsProbabilityMeasure P] {f : A → ℝ} (hf : Measurable f)
    (hb : ∃ B : ℝ, ∀ ω, |f ω| ≤ B) : MemLp f 2 P := by
  obtain ⟨B,h⟩ := hb
  exact .of_bound hf.aestronglyMeasurable B (ae_of_all _ h)

include hx in
/-- Deterministic offsets may diverge as long as the level is asymptotic
to the crossing rank. The maximum is measured on the very same run. -/
theorem gaussian_band_layer_agreement_L2 {D : ℕ → ℝ}
    (ha : Tendsto (fun n => (r (t n) + D n * bandWidth n (t n)) / r (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ ω, (bandLayer M δ t n ω (D n) -
      max 0 (bandMax M δ t n ω - D n))^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  let a := fun n => r (t n) + D n * bandWidth n (t n)
  have h := ((gaussian_band_weight_second M hδ hd hbig ht).const_mul 8).add
    ((gaussian_band_agreement_L2 M hx hδ hd hbig ht ha).const_mul 2)
  rw [mul_zero,mul_zero,add_zero] at h
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) h
  let P := runLaw M.toSamplerData n
  have hw : MemLp (bandWeightError M δ t n) 2 P :=
    band_memLp (bandWeightError_measurable M δ t n) (bandWeightError_bound M δ t n)
  have hh : MemLp (fun ω => bandAt M δ t n ω (D n)) 2 P :=
    band_memLp (bandDeficit_measurable M δ t n (a n)) (bandDeficit_bound M δ t n (a n))
  have hq : MemLp (bandMax M δ t n) 2 P :=
    band_memLp (bandMax_measurable M δ t n) (bandMax_bound M δ t n)
  have hi := hw.integrable_sq.const_mul 8
  have hj := (hh.sub hq).integrable_sq.const_mul 2
  rw [← integral_const_mul,← integral_const_mul]
  erw [← integral_add hi hj]
  have hm : Measurable (fun ω => bandLayer M δ t n ω (D n) - max 0 (bandMax M δ t n ω - D n)) :=
    (bandLayer_measurable M δ t n (D n)).sub (measurable_const.max ((bandMax_measurable M δ t n).sub_const (D n)))
  have hle := bandLayer_agreement_sq M δ t n
  refine integral_mono ((hi.add hj).mono' (hm.pow_const 2).aestronglyMeasurable ?_)
    (hi.add hj) (fun ω => hle ω (D n))
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hle ω (D n)

end ParticleReview.Shrinking
