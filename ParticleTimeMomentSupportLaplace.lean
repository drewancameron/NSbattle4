module

public import ParticleMeshLaw
public import ParticleMeshDisjoint
public import ParticleMeshMomentGrid

/-! # A Laplace bound for the upper tail of the mesh rank law

A small discounted total for the strict cut at a/N leaves at least
half of the live cloud at or above a/N. A continuous function of the
rank moment then bounds the Laplace test from above, up to a term
that decays exponentially in its argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
open scoped BoundedContinuousFunction
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {u a p t : ℝ}

private theorem mesh_total_laplace_limit (hx : M.V x = 0) (u : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Tendsto (fun n => ∫ ω, exp (-t * meshTotal M a n ω (meshIndex u n))
      ∂runLaw M.toSamplerData n) atTop (𝓝 (exp (-a * meshExponent M x t))) := by
  obtain ⟨z,hz,hc⟩ := (meshTest_terminal hx le_rfl ha ht).limits le_rfl ha ht
    (K := fun n _ => meshIndex u n) (fun _ => measurable_const)
    (fun j => (meshIndex_late u j).mono fun _ e _ => e)
    (meshTest_centre hx le_rfl ha ht)
  rw [tendsto_nhds_unique hc (meshCentre_limit M x 0 a ht)] at hz
  simp only [meshIntervalLaplace,meshTotal_zero,sub_zero,integral_complex_ofReal] at hz
  exact Complex.continuous_re.continuousAt.tendsto.comp hz

private theorem meshMoment_lower_half (ha : 0 ≤ a) (hp : 0 < p) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ)
    (h : meshTotal M a n ω k ≤ population n * remainingWeight n k / 2) :
    a^p / 2 ≤ meshMoment M p n ω k := by
  let r := rankMark M (a / population n)
  let f := fun x => (population n * M.mass x)^p
  have hn : 0 < population n := by unfold population; positivity
  have hv : 0 < remainingWeight n k := exp_pos _
  have hcut : liveMean M.toSamplerData n ω k r ≤ 1/2 := by
    rw [(meshTotal_bridge M a n ω k).2]
    exact (min_le_right ..).trans ((div_le_iff₀ (mul_pos hn hv)).mpr (by linarith only [h]))
  have hpoint (y : Point d) : a^p ≤ f y + a^p * r y := by
    unfold r rankMark cutTest
    split
    · rw [mul_one]
      exact le_add_of_nonneg_left (rpow_nonneg (mul_nonneg hn.le ENNReal.toReal_nonneg) _)
    · rename_i hle
      rw [mul_zero,add_zero]
      exact rpow_le_rpow ha ((div_le_iff₀' hn).mp (le_of_not_gt hle)) hp.le
  have htot : a^p ≤ meshMoment M p n ω k + a^p * liveMean M.toSamplerData n ω k r := by
    rw [meshMoment,liveMean,liveMean,← mul_div_assoc,← add_div,le_div_iff₀ (by positivity),
      Finset.mul_sum,← Finset.sum_add_distrib]
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => hpoint (live M.toSamplerData n ω k i))
    simp [Label,nsmul_eq_mul,mul_comm]
  linarith only [htot,mul_le_mul_of_nonneg_left hcut (rpow_nonneg ha p)]

private def meshSupportTest (B : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => min 1 (max 0 (z-B)))
    (continuous_const.min (continuous_const.max (continuous_id.sub continuous_const)))
    1 fun _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (le_max_left ..))]
      exact min_le_left ..

/-- If the rank law were bounded above by B then its strict-cut totals
would have a Laplace transform at most exp(-t u/4) at all positive t
as soon as a^p/2 exceeds B by one. -/
theorem meshRankLaw_laplace_bound (hx : M.V x = 0) (hu : 0 < u) (hp : 0 < p)
    (ha : 0 ≤ a) (ht : 0 ≤ t) {B : ℝ} (hb : B + 1 ≤ a^p/2)
    (hlim : ∀ᵐ z ∂(meshRankLaw M hu hp : Measure ℝ), z ≤ B) :
    exp (-a * meshExponent M x t) ≤ exp (-t * (u/4)) := by
  let X := fun n ω => meshMoment M p n ω (meshIndex u n)
  let f := meshSupportTest B
  have hweak : TendstoInDistribution X atTop id (runLaw M.toSamplerData)
      (meshRankLaw M hu hp : Measure ℝ) := by
    refine ⟨fun n => (meshMoment_measurable M p n _).aemeasurable,aemeasurable_id,?_⟩
    simp only [Measure.map_id]
    exact meshMoment_weak M hu hp
  have hw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hweak.forall_aemeasurable hweak.aemeasurable_limit).mp hweak f
  have hzero : (∫ z, f (id z) ∂(meshRankLaw M hu hp : Measure ℝ)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hlim] with z hz
    change min 1 (max 0 (z-B)) = 0
    rw [max_eq_left (sub_nonpos.mpr hz),min_eq_right zero_le_one]
  rw [hzero] at hw
  have hu' := hw.add_const (exp (-t * (u/4)))
  rw [zero_add] at hu'
  refine le_of_tendsto_of_tendsto (mesh_total_laplace_limit M hx u ha ht) hu' ?_
  filter_upwards [(meshIndex_weight hu).eventually (eventually_ge_nhds (half_lt_self hu))] with n hn
  let k := meshIndex u n
  let P := runLaw M.toSamplerData n
  have hi : Integrable (fun ω => f (X n ω)) P :=
    .of_bound (f.continuous.measurable.comp_aemeasurable
      (hweak.forall_aemeasurable n)).aestronglyMeasurable _ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  let c := exp (-t * (u/4))
  have hc : (∫ _ : Noise M.toSamplerData n, c ∂P) = c := by simp
  change (∫ ω, exp (-t * meshTotal M a n ω k) ∂P) ≤ (∫ ω, f (X n ω) ∂P) + c
  rw [← hc,← integral_add hi (integrable_const _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => exp_nonneg _)
    (hi.add (integrable_const _)) (ae_of_all _ fun ω => ?_)
  change exp (-t * meshTotal M a n ω k) ≤ min 1 (max 0 (X n ω - B)) + c
  rcases le_total (u/4) (meshTotal M a n ω k) with h|h
  · exact le_add_of_nonneg_of_le (le_min zero_le_one (le_max_left ..))
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ht)))
  have hlow : a^p / 2 ≤ X n ω := meshMoment_lower_half M ha hp n ω k
    (h.trans (by linarith only [show u/2 ≤ population n * remainingWeight n k from hn]))
  have h1 : 1 ≤ X n ω - B := by linarith only [hb,hlow]
  rw [min_eq_left (h1.trans (le_max_right ..))]
  exact le_add_of_le_of_nonneg
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
      (meshTotal_nonneg ..))) (exp_nonneg _)

end ParticleReview.Shrinking
