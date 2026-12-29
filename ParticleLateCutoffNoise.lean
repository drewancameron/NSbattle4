module

public import ParticleLateSmallNoise
import BirthSourceMoments

/-! # Noise tails at a moving strict rank

The initial empirical indicator and the complete discounted innovation
path both have variance bounded at the mass scale. Chebyshev's inequality
then gives inverse expected count for deviations by a fixed fraction of
that mass, including the deterministic width error. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

theorem L2Cap.square_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {B t : ℝ} (h : L2Cap μ X B) (ht : 0 ≤ t) :
    t^2 * μ.real {ω | t ≤ X ω} ≤ B^2 := by
  obtain ⟨U,hU,hB,hu⟩ := h
  have he : (lpNorm U 2 μ)^2 = ∫ ω, (U ω)^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hU.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow,← one_div,Real.norm_eq_abs,
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (U ω))]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω => sq_nonneg (U ω)) hU.integrable_sq (t^2)).trans
      (he.ge.trans (pow_le_pow_left₀ lpNorm_nonneg hB 2)))
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω hw =>
    pow_le_pow_left₀ ht (le_trans hw (hu ω)) 2) (sq_nonneg _)

private theorem rank_initial (M : Model d) (n : ℕ) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    L2Cap (runLaw M.toSamplerData n) (fun ω =>
      Real.sqrt (population n) * |gridTotal (.gaussian M) (rankMark M a) n ω 0 - a|)
      (Real.sqrt a) := by
  let S := RefreshSchedule.gaussian M
  let g := rankMark M a
  let X ω := Real.sqrt (population n) * (gridTotal S g n ω 0 - a)
  have hg := rankMark_measurable M a
  have bg := rankMark_bound M a
  have hN : 0 < population n := by unfold population; positivity
  have ha0 := ha.1
  have hm : Measurable X := ((measurable_gridTotal S hg n 0).sub_const a).const_mul _
  have hi : MemLp X 2 (runLaw M.toSamplerData n) := by
    refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt (population n) * (1+a)) ?_
    refine ae_of_all _ fun ω => ?_
    unfold X
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_gridTotal S bg n ω 0) (abs_of_nonneg ha0).le)) (Real.sqrt_nonneg _)
  have hh := integral_initial_source_sq M.toSamplerData n hg
    (MemLp.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ bg))
  have hb := hh.1.le.trans hh.2
  have hsq (x) : rankMark M a x ^ 2 = rankMark M a x := by unfold rankMark cutTest; split <;> simp
  simp only [hsq,integral_rankMark M ha] at hb
  have hl : lpNorm X 2 (runLaw M.toSamplerData n) ≤ Real.sqrt a := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [lpNorm_two_sq_eq_integral_sq _ hm,Real.sq_sqrt ha0]
    simpa [X,S,g,gridTotal,remainingWeight,RefreshSchedule.gaussian_liveMean] using hb
  apply (L2Cap.of_norm hi hl).upper
  intro ω
  unfold X
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem gaussian_rank_tail (M : Model d) {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ {a : ℝ}, a ∈ Ioc (0:ℝ) 1 →
      (runLaw M.toSamplerData n).real {ω |
        c * a ≤ |gridTotal (.gaussian M) (rankMark M a) n ω 0 - a| +
          lateNoiseSup (.gaussian M) (rankMark M a) n 0 ω / Real.sqrt (population n) +
          4 / population n} ≤ D / (population n * a) := by
  obtain ⟨C,hC,h⟩ := gaussian_small_noise M
  let D := (5+2*C)^2 / c^2
  refine ⟨max 1 D,zero_le_one.trans (le_max_left ..),?_⟩
  intro n a ha
  let S := RefreshSchedule.gaussian M
  let g := rankMark M a
  let μ := runLaw M.toSamplerData n
  have hp := ha.1
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨hp.le,ha.2⟩
  have hN : 0 < population n := by unfold population; positivity
  have hR : 0 < Real.sqrt (population n) := by positivity
  have hna := mul_pos hN hp
  rcases le_total (population n*a) 1 with hl|hl
  · exact (measureReal_mono (subset_univ _)).trans (probReal_univ.le.trans
      ((one_le_div hna).mpr (hl.trans (le_max_left ..))))
  have hl' : 1 / population n ≤ a := (div_le_iff₀ hN).mpr (hl.trans_eq (mul_comm ..))
  have hu := (h n 0 ha').2 (rankMark_measurable M a) (rankMark_bound M a)
    (fun _ hx => ite_eq_right hx.not_gt)
  have hs : Real.sqrt (a + 1 / population n) ≤ 2 * Real.sqrt a := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hp.le]
    linarith
  have hr : 4 / Real.sqrt (population n) ≤ 4 * Real.sqrt a := by
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Real.sqrt_div zero_le_one,Real.sqrt_one] using Real.sqrt_le_sqrt hl'
  let X ω := |gridTotal S g n ω 0 - a| +
    lateNoiseSup S g n 0 ω / Real.sqrt (population n) + 4 / population n
  have hx : L2Cap μ (fun ω => Real.sqrt (population n) * X ω) ((5+2*C)*Real.sqrt a) := by
    apply ((((rank_initial M n ha').add hu).add
      (L2Cap.const μ (by positivity : 0 ≤ 4 / Real.sqrt (population n)))).weaken ?_).upper
    · intro ω
      unfold X
      rw [mul_add,mul_add,mul_div_cancel₀ _ hR.ne',
        show Real.sqrt (population n) * (4/population n) = 4 / Real.sqrt (population n)
          by field_simp; rw [Real.sq_sqrt hN.le]]
    · linarith only [mul_le_mul_of_nonneg_left hs hC,hr]
  have hb := hx.square_tail (by positivity : 0 ≤ Real.sqrt (population n) * (c*a))
  simp only [mul_le_mul_iff_right₀ hR,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hN.le] at hb
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right (1:ℝ) D) hna.le)
  change μ.real {ω | c * a ≤ X ω} ≤ (5+2*C)^2 / c^2 / (population n*a)
  rw [le_div_iff₀ hna,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hb]

end ParticleReview.Shrinking
