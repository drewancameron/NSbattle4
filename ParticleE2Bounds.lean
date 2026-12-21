module

public import ParticleE2Acceptance
public import ParticleE2Peak
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # E2. The fixed Gaussian coefficient lies strictly between zero and two

At time zero every proposed destination passes the mass cut. Positivity
of acceptance there and continuity suffice for strict loss on an interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) (x : Point d)

theorem rareAcceptance_zero_pos : 0 < rareAcceptance M 0 x := by
  let f := fun e => massAcceptance M (r 0) x (x + e)
  have hp (e) : 0 < f e := by
    have h : M.mass (x + e) < r 0 := by simpa [r] using M.mass_lt_one (x + e)
    rw [show f e = min 1 (M.p (x + e) / M.p x) from ite_eq_left h]
    exact lt_min zero_lt_one (div_pos (M.p_pos _) (M.p_pos _))
  have hm : Measurable f := by
    have hy : Measurable (fun e => x + e) := measurable_const_add x
    exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
      (measurable_const.min ((M.p_smooth.continuous.measurable.comp hy).div_const _))
      measurable_const
  have hi : Integrable f M.proposal := .of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun e => by
      rw [Real.norm_eq_abs,abs_of_pos (hp e)]
      exact (massAcceptance_mem_Icc ..).2)
  have hs : Function.support f = univ := eq_univ_of_forall fun e => (hp e).ne'
  exact (integral_pos_iff_support_of_nonneg (fun e => (hp e).le) hi).mpr
    (by rw [hs,measure_univ]; exact zero_lt_one)

theorem rareDecay_zero_lt_one : rareDecay M x 0 < 1 := by
  have h : rareHolding M 0 x < 1 := by
    unfold rareHolding
    exact pow_lt_one₀ (sub_nonneg.mpr (rareAcceptance_mem_Icc M 0 x).2)
        (sub_lt_self _ (rareAcceptance_zero_pos M x)) M.T_pos.ne'
  have hc : Continuous (fun v => rareHolding M v x) := by
    have hpair : Continuous (fun v : ℝ => (v,x)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def,Function.uncurry_apply_pair] using
      (continuous_rareHolding M).comp hpair
  have hn : {v : ℝ | rareHolding M v x < 1} ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc continuous_const).mem_nhds h)
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have hi := integrableOn_rareLoss M (rareHolding_tail M) x (le_refl 0)
  have hp : 0 < ∫ v in Ioi (0 : ℝ), 1 - rareHolding M v x := by
    have hnn : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ 1 - rareHolding M v x :=
      ae_of_all _ fun v => sub_nonneg.mpr (rareHolding_mem_Icc M v x).2
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnn hi).mpr
    refine lt_of_lt_of_le (show 0 < volume (Ioo 0 u) by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)) (measure_mono ?_)
    intro v hv
    exact ⟨(sub_pos.mpr (show rareHolding M v x < 1 from hsub hv)).ne',hv.1⟩
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by norm_num) hp)

theorem rareDecay_mem_Ioc (s : ℝ) : rareDecay M x s ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num) (integral_nonneg fun v => sub_nonneg.mpr (rareHolding_mem_Icc M v x).2))⟩

theorem rareCoefficient_mem_Ioo : rareCoefficient M x ∈ Ioo 0 2 := by
  have hp (s : ℝ) : 0 ≤ r s * rareDecay M x s :=
    mul_nonneg (Real.exp_pos _).le (rareDecay_mem_Ioc M x s).1.le
  have hu : (∫ s in Ioi (0 : ℝ), r s * rareDecay M x s) ≤ 1 :=
    (integral_mono_of_nonneg (ae_of_all _ hp) (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun s => mul_le_of_le_one_right (Real.exp_pos _).le
        (rareDecay_mem_Ioc M x s).2)).trans_eq integral_exp_neg_Ioi_zero
  exact ⟨add_pos_of_pos_of_nonneg (rareDecay_mem_Ioc M x 0).1 (integral_nonneg hp),
    (add_lt_add_of_lt_of_le (rareDecay_zero_lt_one M x) hu).trans_eq (by norm_num)⟩

end ParticleReview
