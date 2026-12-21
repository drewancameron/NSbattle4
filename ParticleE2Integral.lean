module

public import ParticleE2Peak
import MassRegularity
import EvidenceLikelihoodVariance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # E2. Terminal averaging of the squared holding response

The terminal prior concentrates in every neighbourhood of the peak. To use
this with varying integrands we take a joint limit in the upper time and
the seed, with a single integrable envelope for the whole tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- Every sufficiently small strict mass cut lies entirely in the
specified neighbourhood of a potential minimum. -/
theorem rareCut_contracts {x : Point d} (hx : M.V x = 0)
    {U : Set (Point d)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ b in atTop, ∀ y, M.mass y < r b → y ∈ U := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  let v := M.hessianLowerBound / 2 * δ ^ 2
  have hv : 0 < v := mul_pos (half_pos M.hessianLowerBound_pos) (sq_pos_of_pos hδ)
  have hp : 0 < M.sublevelCDF v :=
    lt_of_le_of_lt (show 0 ≤ M.sublevelCDF 0 from measureReal_nonneg)
      (M.strictMonoOn_sublevelCDF (show (0:ℝ) ∈ Ici 0 from le_rfl) hv.le hv)
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hp] with b hb
  intro y hy
  apply hball
  rw [Metric.mem_ball,dist_eq_norm]
  by_contra! h
  have hvy : v ≤ M.V y := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2)
    (half_pos M.hessianLowerBound_pos).le).trans (M.potential_quadratic_lowerBound hx y)
  exact (hy.trans hb).not_ge (M.monotone_sublevelCDF hvy)

/-- A varying mark with a joint limit at the peak converges in the
terminal conditional mean. Only local control of the mark is needed. -/
private theorem terminal_mean_limit {x : Point d} (hx : M.V x = 0)
    {F : ℝ → Point d → ℝ} {L : ℝ} (hm : ∀ b, Measurable (F b))
    (hl : Tendsto (Function.uncurry F) (atTop ×ˢ 𝓝 x) (𝓝 L)) :
    Tendsto (fun b => fluidLiveMean M b (F b)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB,U,hU,hBU⟩ := Filter.mem_prod_iff.mp
    (Metric.tendsto_nhds.mp hl (ε/2) (half_pos hε))
  filter_upwards [hB,rareCut_contracts M hx hU,eventually_ge_atTop (0:ℝ)] with b hb hcut hb0
  let := trimmedLaw_probability M hb0
  have ha : ∀ᵐ y ∂trimmedLaw M b, M.mass y < r b :=
    (ae_restrict_mem (μ := M.prior) (measurableSet_lt M.measurable_mass
      (measurable_const (a := r b)))).filter_mono (Measure.ae_smul_measure_le _)
  have he : ∀ᵐ y ∂trimmedLaw M b, ‖F b y - L‖ ≤ ε / 2 := by
    filter_upwards [ha] with y hy
    rw [← dist_eq_norm]
    exact (show dist (F b y) L < ε / 2 from hBU (a := (b,y)) ⟨hb,hcut y hy⟩).le
  have hi : Integrable (F b) (trimmedLaw M b) := by
    have hi' := Integrable.of_bound ((hm b).sub measurable_const).aestronglyMeasurable _ he
    simpa using hi'.add (integrable_const L)
  rw [dist_eq_norm,← integral_trimmedLaw]
  have h := norm_integral_le_of_norm_le_const he
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,mul_one] at h
  exact h.trans_lt (half_lt_self hε)

private theorem rareLoss_limit
    (htail : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ x, 1 - rareHolding M s x ≤ C * r s)
    (x : Point d) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun q : ℝ × Point d => ∫ v in Ioo s q.1, 1 - rareHolding M v q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (∫ v in Ioi s, 1 - rareHolding M v x)) := by
  obtain ⟨C,hC0,hC⟩ := htail
  simp only [← Ioi_inter_Iio,← setIntegral_indicator measurableSet_Iio]
  apply tendsto_integral_filter_of_dominated_convergence (fun v => C * r v)
  · refine Eventually.of_forall fun q => ?_
    have hm : Measurable (fun v => rareHolding M v q.2) :=
      (measurable_rareHolding M).of_uncurry_right
    exact ((measurable_const.sub hm).indicator measurableSet_Iio).aestronglyMeasurable
  · refine Eventually.of_forall fun q => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    by_cases h : v ∈ Iio q.1
    · rw [indicator_of_mem h,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (rareHolding_mem_Icc M v q.2).2)]
      exact hC v (hs.trans (le_of_lt hv)) q.2
    · rw [indicator_of_notMem h,norm_zero]
      exact mul_nonneg hC0 (Real.exp_pos _).le
  · exact Integrable.const_mul (integrableOn_exp_neg_Ioi s) C
  · refine ae_of_all _ fun v => ?_
    have hq : Tendsto (fun q : ℝ × Point d => (v,q.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (v,x)) := tendsto_const_nhds.prodMk_nhds tendsto_snd
    have h : Tendsto (fun q : ℝ × Point d => rareHolding M v q.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (rareHolding M v x)) :=
      by simpa only [Function.comp_def,Function.uncurry_apply_pair] using
        ((continuous_rareHolding M).tendsto (v,x)).comp hq
    apply (tendsto_const_nhds.sub h).congr'
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop v)] with q hq
    exact (indicator_of_mem (show v ∈ Iio q.1 from hq) (fun w => 1 - rareHolding M w q.2)).symm

/-- Exact normalization of the all-rejection second moment at an earlier
time. The expectation on the right is under the terminal live law. -/
theorem rareResponse_scaled {s b : ℝ} (hsb : s ≤ b) :
    r b * fluidLiveMean M s (fun y => rareResponse M s b y * rareResponse M s b y) =
      r s * fluidLiveMean M b (fun y =>
        Real.exp (-2 * ∫ v in Ioo s b, 1 - rareHolding M v y)) := by
  let F (y : Point d) := Real.exp (-2 * ∫ v in Ioo s b, 1 - rareHolding M v y)
  have he : cutTest M (r s) (fun y => rareResponse M s b y * rareResponse M s b y) =
      (fun y => Real.exp (2 * (b - s)) * cutTest M (r b) F y) := by
    funext y
    by_cases hy : M.mass y < r b
    · have hy' : M.mass y < r s :=
        hy.trans_le (Real.exp_le_exp.mpr (neg_le_neg hsb))
      have hi : IntegrableOn (fun v => rareHolding M v y) (Ioo s b) := by
        have hm : Measurable (fun v => rareHolding M v y) :=
          (measurable_rareHolding M).of_uncurry_right
        refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun v => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (rareHolding_mem_Icc M v y).1]
        exact (rareHolding_mem_Icc M v y).2
      simp only [rareResponse,cutTest,hy,hy',ite_true,F,← Real.exp_add]
      rw [integral_sub (integrable_const _) hi,setIntegral_const, Real.volume_real_Ioo_of_le hsb,
        smul_eq_mul]
      congr 1
      ring
    · simp [rareResponse,cutTest,hy]
  rw [fluidLiveMean,fluidLiveMean,he,integral_const_mul]
  change r b * (Real.exp (2 * (b-s)) * (∫ y, cutTest M (r b) F y ∂M.prior) / r s) =
    r s * ((∫ y, cutTest M (r b) F y ∂M.prior) / r b)
  rw [r,r,div_eq_mul_inv,div_eq_mul_inv,← Real.exp_neg,← Real.exp_neg]
  generalize (∫ y, cutTest M _ F y ∂M.prior) = A
  rw [mul_right_comm (Real.exp (2 * (b - s))) A,← mul_assoc,← Real.exp_add,← Real.exp_add,
    mul_comm A,← mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- At each fixed earlier time, including initialization, the rescaled
second moment of the all-rejection response tends to the peak decay
multiplied by the mass at that earlier time. -/
theorem rareResponse_limit
    (htail : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ x, 1 - rareHolding M s x ≤ C * r s)
    {x : Point d} (hx : M.V x = 0) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun b => r b * fluidLiveMean M s (fun y =>
      rareResponse M s b y * rareResponse M s b y)) atTop (𝓝 (r s * rareDecay M x s)) := by
  let F (b : ℝ) (y : Point d) := Real.exp (-2 * ∫ v in Ioo s b, 1 - rareHolding M v y)
  have hm (b : ℝ) : Measurable (F b) := by
    have hi : Measurable (fun y => ∫ v in Ioo s b, 1 - rareHolding M v y) :=
      (measurable_const.sub (measurable_rareHolding M)).stronglyMeasurable.integral_prod_left'.measurable
    exact Real.measurable_exp.comp (measurable_const.mul hi)
  have hl : Tendsto (Function.uncurry F) (atTop ×ˢ 𝓝 x) (𝓝 (rareDecay M x s)) :=
    ((rareLoss_limit M htail x hs).const_mul (-2)).rexp
  apply ((terminal_mean_limit M hx hm hl).const_mul (r s)).congr'
  filter_upwards [eventually_ge_atTop s] with b hb
  exact (rareResponse_scaled M hb).symm

end ParticleReview
