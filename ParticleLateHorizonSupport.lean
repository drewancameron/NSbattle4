module

public import ParticleLateHorizon
public import ParticleE2
import all ParticleE2Population
import all InitialPathCLT

/-! # Necessary mass for Gaussian comparison of the moving unit cut

The centered record is bounded below by −√N. In contrast, the Gaussian
variance grows like a positive constant times exp(H). If N exp(−H)
is bounded, a fixed Gaussian left tail falls outside even an enlarged
support of the raw paths.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
open scoped NNReal
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d} {H : ℕ → ℝ} {F : Fin a → PathTest d} {i : Fin a}

private theorem normal_tail (x : ℝ) : 0 < (gaussianReal 0 1).real (Iic x) := by
  let f := gaussianPDFReal 0 1
  have hp (y) : 0 < f y := gaussianPDFReal_pos _ _ _ one_ne_zero
  have hs : Function.support f = univ := eq_univ_of_forall fun y => (hp y).ne'
  rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun y => (hp y).le))]
  exact (integral_pos_iff_support_of_nonneg (fun y => (hp y).le)
    (integrable_gaussianPDFReal 0 1).integrableOn).mpr
      (by rw [hs,Measure.restrict_apply_univ]; simp)

private theorem scaled_tail {x R V : ℝ} (hv : 0 ≤ V) (hx : 0 ≤ x)
    (hr : 0 ≤ R) (hrv : R^2 ≤ x^2 * V) :
    (gaussianReal 0 1).real (Iic (-(2*x))) ≤ (gaussianReal 0 V.toNNReal).real (Iic (-(2*R))) := by
  have hm : (gaussianReal 0 1).map (Real.sqrt V * ·) = gaussianReal 0 V.toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact Subtype.ext ((Real.sq_sqrt hv).trans (Real.coe_toNNReal _ hv).symm)
  have hs : R ≤ x * Real.sqrt V := by
    apply (sq_le_sq₀ hr (by positivity)).mp
    rwa [mul_pow,Real.sq_sqrt hv]
  rw [← hm, measureReal_def, measureReal_def,
    Measure.map_apply (show Measurable (Real.sqrt V * · : ℝ → ℝ) by fun_prop) measurableSet_Iic]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro y hy
  change y ≤ -(2*x) at hy
  change Real.sqrt V * y ≤ -(2*R)
  linarith only [hs,mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg V)]

theorem RawComparison.support {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B ε R : ℝ} {W : Ω → ClockInterval B → Fin a → ℝ}
    {Q : ProbabilityMeasure (LimitPaths B (Fin a))} (h : RawComparison μ W Q ε)
    (he : ε ∈ Icc (0:ℝ) 1) (t : ClockInterval B) (i : Fin a) {v : ℝ≥0}
    (hg : Q.toMeasure.map (fun w => w t i) = gaussianReal 0 v)
    (hR : 1 ≤ R) (hw : ∀ ω, -R ≤ W ω t i) :
    (gaussianReal 0 v).real (Iic (-(2*R))) ≤ ε := by
  let A := {w : ClockInterval B → Fin a → ℝ | w t i ≤ -(2*R)}
  obtain ⟨U,_,hu,hq⟩ := (h A).2
  have hu' : U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ω hω
    obtain ⟨w,hw',s,hs,hd⟩ := hu hω
    have hx := (dist_pi_le_iff (dist_nonneg.trans (hd t))).mp (hd t) i
    rw [Real.dist_eq,abs_le] at hx
    change w t i ≤ -(2*R) at hw'
    linarith only [hw ω,hR,hw',hs,hx.2,he.2]
  rw [hu',measure_empty,zero_add] at hq
  have hc : Continuous (fun w : LimitPaths B (Fin a) => w t i) :=
    (continuous_apply i).comp (continuous_eval_const t)
  rw [← hg,measureReal_def,Measure.map_apply hc.measurable measurableSet_Iic]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq).trans_eq (ENNReal.toReal_ofReal he.1)

private theorem unit_eval {B : ℝ} (Q : ProbabilityMeasure (LimitPaths B (Fin a)))
    (h : ScheduledPathCLT M B (jointPathValue (.gaussian M) F (B+1))
      (jointPathCov (.gaussian M) F) Q) (t : ClockInterval B) (i : Fin a) :
    Q.toMeasure.map (fun w => w t i) =
      gaussianReal 0 (jointPathCov (.gaussian M) F t i t i).toNNReal := by
  let T := fun _ : Fin 1 => t
  let I := fun _ : Fin 1 => i
  let V := pathCovariance (jointPathCov (.gaussian M) F) T I
  obtain ⟨hp,hg⟩ := h.evaluations 1 T I
  have he : 0 ≤ V 0 0 ∧ (multivariateGaussian 0 V).map (fun z => z 0) =
      gaussianReal 0 (V 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  change Q.toMeasure.map (pathEvaluation T I) = multivariateGaussian 0 V at hg
  refine Eq.trans ?_ he.2
  change _ = (multivariateGaussian 0 V).map L
  rw [← hg,Measure.map_map L.continuous.measurable (continuous_pathEvaluation T I).measurable]
  rfl

private theorem unit_variance (M : Model d) (hi : F i = .record (.unitCut d)) :
    ∃ c T : ℝ, 0 < c ∧ 0 ≤ T ∧ ∀ b ≥ T, c ≤ r b * jointPathCov (.gaussian M) F b i b i := by
  obtain ⟨x,hx⟩ := M.minimum_zero
  have hp := (rareCoefficient_mem_Ioo M x).1
  obtain ⟨T,ht⟩ := eventually_atTop.mp
    (((rareThreshold_limit M hx).eventually_const_lt (half_lt_self hp)).and (eventually_ge_atTop 0))
  refine ⟨_,T,half_pos hp,(ht T le_rfl).2,fun b hb => ?_⟩
  apply (ht b hb).1.le.trans_eq
  rw [← rare_cov_gaussian M b]
  unfold jointPathCov
  rw [hi]
  rfl

private theorem unit_lower (M : Model d) (hi : F i = .record (.unitCut d))
    {B : ℝ} (hB : 0 ≤ B) (cap : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    -Real.sqrt (population n) ≤ jointPathValue (.gaussian M) F cap n ω B i := by
  let S := RefreshSchedule.gaussian M
  let g := rankMark M (r B)
  have hn : 0 < population n := by unfold population; positivity
  have hp : 0 ≤ S.recordAt n ω B g := by
    have hm := S.recordMean_nonneg n ω (completed n B) (f := g) (rankMark_nonneg M _)
    simp only [RefreshSchedule.recordAt]
    split
    · exact hm
    · exact add_nonneg hm (div_nonneg (mul_nonneg
        (sub_nonneg.mpr (Nat.floor_le (mul_nonneg hn.le hB))) (rankMark_nonneg ..)) hn.le)
  simp only [jointPathValue,hi,PathTest.observation,PathTest.centre,RecordCutTest.test,
    RecordCutTest.unitCut,ite_true,fluidRecordMean_cutTest,fluidLiveMean_one M hB]
  change -Real.sqrt (population n) ≤ Real.sqrt (population n) * (S.recordAt n ω B g - 1)
  linarith only [mul_nonneg (Real.sqrt_nonneg (population n)) hp]

/-- Any expanding comparison as in `growingRawCLT` whose coordinates
include the moving unit cut requires N exp(−H) tending to infinity.
Neither the Gaussian path law nor the cap needs to be fixed across
choices of the allowance. -/
theorem gaussian_horizon_necessary (M : Model d) (hi : F i = .record (.unitCut d))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∃ (Q : ProbabilityMeasure (LimitPaths (H n) (Fin a))) (cap : ℝ),
        ScheduledPathCLT M (H n) (jointPathValue (.gaussian M) F (H n+1))
          (jointPathCov (.gaussian M) F) Q ∧
        RawComparison (runLaw M.toSamplerData n)
          (fun ω t => jointPathValue (.gaussian M) F cap n ω t) Q ε) :
    Tendsto (fun n => population n * r (H n)) atTop atTop := by
  obtain ⟨c,T,hc,ht,hv⟩ := unit_variance M hi
  have hp : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  let L := max 1 b
  have hL : 0 < L := one_pos.trans_le (le_max_left ..)
  let x := Real.sqrt (L/c)
  let p := (gaussianReal 0 1).real (Iic (-(2*x)))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hpos : 0 < p := normal_tail _
  have hr : 0 < r T := Real.exp_pos _
  filter_upwards [h (min 1 (p/2)) (lt_min one_pos (half_pos hpos)),
    hp.eventually (eventually_ge_atTop (L/r T))] with n hn hn'
  have hN : 0 < population n := by unfold population; positivity
  have hN1 : 1 ≤ Real.sqrt (population n) := Real.one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  apply le_trans (le_max_right (1:ℝ) b)
  by_contra! hs
  have hb : T ≤ H n := by
    by_contra! h'
    have hm := Real.exp_le_exp.mpr (neg_le_neg h'.le)
    exact hs.not_ge (((div_le_iff₀ hr).mp hn').trans (mul_le_mul_of_nonneg_left hm hN.le))
  let V := jointPathCov (.gaussian M) F (H n) i (H n) i
  have hvc : c ≤ r (H n) * V := hv _ hb
  have hr' : 0 < r (H n) := Real.exp_pos _
  have hv0 : 0 ≤ V := nonneg_of_mul_nonneg_right (hc.le.trans hvc) hr'
  have hsq : (Real.sqrt (population n))^2 ≤ x^2 * V := by
    rw [Real.sq_sqrt hN.le,show x^2 = L/c from Real.sq_sqrt (by positivity),
      div_mul_eq_mul_div,le_div_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left hvc hN.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs.le hv0)
  obtain ⟨Q,cap,hQ,hraw⟩ := hn
  have he := unit_eval Q hQ ⟨H n,ht.trans hb,le_rfl⟩ i
  have hu := hraw.support ⟨le_min zero_le_one (half_pos hpos).le,min_le_left ..⟩
    _ i he hN1 (unit_lower M hi (ht.trans hb) cap n)
  exact (half_lt_self hpos).not_ge (((scaled_tail hv0 hx (Real.sqrt_nonneg _) hsq).trans hu).trans
    (min_le_right ..))

end ParticleReview.Shrinking
