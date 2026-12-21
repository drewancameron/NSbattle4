module

public import ParticleRowL2
import all RefreshComparison

/-! # Testing the record comparison along a measurable family of marks

T1 uses this with the supported forcing. The exceptional times in the drift
proof for a fixed deterministic test need never be chosen jointly here.
For each parameter the terminal record comparison is already available. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {F : ℝ → Point d → ℝ} {C t : ℝ}

private theorem abs_weight {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : |r s * x| ≤ |x| := by
  rw [abs_mul, abs_of_pos (show 0 < r s from Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))

theorem integrable_record_pair (hf : Measurable (Function.uncurry F))
    (hb : ∀ s x, |F s x| ≤ C) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    IntegrableOn (fun s => r s * S.centeredRecord n ω s (F s)) (Ioo 0 t) ∧
    IntegrableOn (fun s => r s * S.backwardNoise s (F s) n ω) (Ioo 0 t) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hC := (abs_nonneg _).trans (hb 0 0)
  let D := 2 * Real.sqrt (population n) * (1+t)
  constructor
  · refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hr.mul (S.measurable_centeredRecord_param n (measurable_const (a := ω))
        measurable_id hf)).aestronglyMeasurable (D*C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply (abs_weight hs.1.le _).trans
    apply (S.abs_centeredRecord_le n ω hs.1.le
      (hf.comp (measurable_const.prodMk measurable_id)) (hb s)).trans
    unfold D
    gcongr
    exact hs.2.le
  · refine IntegrableOn.of_bound measure_Ioo_lt_top
      (hr.mul (S.measurable_backwardNoise_param n (measurable_const (a := ω))
        measurable_id hf)).aestronglyMeasurable (D*(C*Real.exp (2*t))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (abs_weight hs.1.le _).trans (S.abs_backwardNoise_le n ω ⟨hs.1.le,hs.2.le⟩ (hb s))

/-- A weighted integral of the scheduled G2T.59 errors vanishes in row L².
Only a common envelope and joint Borel measurability of the marks are needed. -/
theorem integrated_comparison (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable (Function.uncurry F)) (hb : ∀ s x, |F s x| ≤ C) :
    RowL2 M (fun n ω => ∫ s in Ioo 0 t, r s * S.recordComparisonError n ω s (F s)) := by
  let μ := runLaw M.toSamplerData
  let U := Ioo (0:ℝ) t
  let E (n : ℕ) (s : ℝ) (ω : Noise M.toSamplerData n) :=
    r s * S.recordComparisonError n ω s (F s)
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hC := (abs_nonneg _).trans (hb 0 0)
  have hF (s) : Measurable (F s) := hf.comp (measurable_const.prodMk measurable_id)
  have hm n : Measurable (fun p : U × Noise M.toSamplerData n => E n p.1 p.2) := by
    have hs : Measurable (fun p : U × Noise M.toSamplerData n => (p.1 : ℝ)) :=
      measurable_subtype_coe.comp measurable_fst
    have hG : Measurable (Function.uncurry (fun p : U × Noise M.toSamplerData n => F p.1)) :=
      hf.comp ((hs.comp measurable_fst).prodMk measurable_snd)
    exact (hr.comp hs).mul ((S.measurable_centeredRecord_param n measurable_snd hs hG).sub
      (S.measurable_backwardNoise_param n measurable_snd hs hG))
  let D n := 2 * Real.sqrt (population n) * (1+t)
  have hbd n s (hs : s ∈ U) ω :
      |E n s ω| ≤ D n*C + D n*(C*Real.exp (2*t)) := by
    apply (abs_weight hs.1.le _).trans
    apply (abs_sub ..).trans
    exact add_le_add ((S.abs_centeredRecord_le n ω hs.1.le (hF s) (hb s)).trans
      (by unfold D; gcongr; exact hs.2.le))
      (S.abs_backwardNoise_le n ω ⟨hs.1.le,hs.2.le⟩ (hb s))
  refine ⟨fun n => RefreshSchedule.integral_memLp (μ n) (E n) (hm n) (hbd n),
    squeeze_zero (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_setIntegral_le_setIntegral_lpNorm volume (μ n) measurableSet_Ioo
        measure_Ioo_lt_top (E n) (hm n) (hbd n)) ?_⟩
  obtain ⟨K,_,hK⟩ := S.error_bound hrev ht
  have he n s : lpNorm (E n s) 2 (μ n) =
      r s * lpNorm (fun ω => S.recordComparisonError n ω s (F s)) 2 (μ n) := by
    change lpNorm (r s • _) 2 (μ n) = _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (show 0 ≤ r s from (Real.exp_pos _).le)]
  have hc := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict U) (F := fun n s => lpNorm (E n s) 2 (μ n)) (f := fun _ => (0:ℝ))
    (fun _ => K*C)
    (fun n => (integrableOn_lpNorm_two_section volume (μ n) measurableSet_Ioo
      measure_Ioo_lt_top (E n) (hm n) (hbd n)).aestronglyMeasurable)
    (integrableOn_const (by simp [U])) (fun n => ?_) ?_
  · simpa only [integral_zero] using hc
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg lpNorm_nonneg, he]
    exact (mul_le_of_le_one_left lpNorm_nonneg (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr hs.1.le))).trans (hK n s ⟨hs.1.le,hs.2.le⟩ (hF s) (hb s)).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp_rw [he]
    simpa only [mul_zero] using (S.recordComparisonError_tendsto_of_borel hrev
      (show s ∈ Icc 0 t from ⟨hs.1.le,hs.2.le⟩) (hF s) (hb s)).const_mul (r s)

end ParticleReview
