module

public import ParticleMatrixConvolution
import all RefreshRandomWalkBalance
import PolarSublevel

/-! # Positivity of the accepted part of one Gaussian Metropolis step

Against prior density, acceptance contributes the minimum of the two
endpoint densities. Layering this minimum puts both endpoints under the
same density cutoff, so the Gaussian square identity applies to each layer. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling NestedSampling.EvidenceBounds Set
namespace ParticleReview
variable {d : ℕ} (M : Model d) (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosDef) (s : ℝ)
include hB

/-- The absolute integrability needed for the layer interchange follows
from the original prior density, without a spatial volume bound. -/
private theorem matrixMinDensity_positive (f : Point d → ℝ) (hf : BB f) :
    0 ≤ ∫ p : Point d × Point d,
      min (M.p p.1) (M.p (p.1+p.2)) * (f p.1 * f (p.1+p.2))
        ∂volume.prod (multivariateGaussian 0 B) := by
  let E := Point d × Point d
  let μ : Measure E := volume.prod (multivariateGaussian 0 B)
  let m (p : E) := min (M.p p.1) (M.p (p.1 + p.2))
  let g (p : E) := f p.1 * f (p.1 + p.2)
  let L (q : E × ℝ) := if 0 < q.2 ∧ q.2 < m q.1 then g q.1 else 0
  have hm (p) : 0 ≤ m p := le_min (M.p_pos _).le (M.p_pos _).le
  have hM : Measurable m := (M.p_smooth.continuous.measurable.comp measurable_fst).min
    (M.p_smooth.continuous.measurable.comp (measurable_fst.add measurable_snd))
  have hg : BB g := (hf.comp measurable_fst).mul (hf.comp (measurable_fst.add measurable_snd))
  have hL : Measurable L :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hM.comp measurable_fst)))
      (hg.meas.comp measurable_fst) measurable_const
  have he (p : E) : (fun t => L (p,t)) = (Ioo 0 (m p)).indicator (fun _ => g p) := by
    funext t
    simp [L,Set.indicator]
  have hi : Integrable L (μ.prod volume) := by
    apply (integrable_prod_iff hL.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun p => ?_,?_⟩
    · rw [he p]
      exact (integrableOn_const (measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
    · obtain ⟨C,hC⟩ := hg.bound
      have h0 : 0 ≤ C := (abs_nonneg _).trans (hC (0,0))
      have hp : Integrable (fun p : E => M.p p.1 * C) μ :=
        (M.integrable_priorDensity.comp_fst _).mul_const C
      apply hp.mono' hL.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      refine ae_of_all _ fun p => ?_
      have hen : (fun t => ‖L (p,t)‖) = (Ioo 0 (m p)).indicator (fun _ => ‖g p‖) := by
        funext t
        change ‖(fun w => L (p,w)) t‖ = _
        rw [he p,norm_indicator_eq_indicator_norm]
      rw [hen,integral_indicator measurableSet_Ioo,setIntegral_const,
        Real.volume_real_Ioo_of_le (hm p),sub_zero,smul_eq_mul,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hm p) (norm_nonneg _))]
      exact mul_le_mul (min_le_left _ _) (hC p) (norm_nonneg _) (M.p_pos _).le
  have hpos : 0 ≤ ∫ q, L q ∂μ.prod volume := by
    rw [integral_prod_symm _ hi]
    apply integral_nonneg_of_ae
    filter_upwards [hi.prod_left_ae] with t ht
    let h (x : Point d) := if 0 < t ∧ t < M.p x then f x else 0
    have hh : Measurable h := Measurable.ite
      ((measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_const (a := t))).inter
        (measurableSet_lt (measurable_const (a := t)) M.p_smooth.continuous.measurable))
      hf.meas measurable_const
    have heq : (fun p => L (p,t)) = (fun p : E => h p.1 * h (p.1+p.2)) := by
      funext p
      by_cases ht0 : 0 < t
      · by_cases ha : t < M.p p.1 <;> by_cases hb : t < M.p (p.1 + p.2) <;>
          simp [L,m,g,h,lt_min_iff,ht0,ha,hb]
      · simp [L,h,ht0]
    rw [heq] at ht ⊢
    rw [matrixNormal_square B hB h hh ht]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [integral_prod _ hi] at hpos
  refine hpos.trans_eq (integral_congr_ae (ae_of_all _ fun p => ?_))
  change (∫ t, L (p,t)) = m p * g p
  rw [he p,integral_indicator measurableSet_Ioo,setIntegral_const,
    Real.volume_real_Ioo_of_le (hm p),sub_zero,smul_eq_mul]

/-- The accepted term alone is positive in quadratic forms, for any
bounded Borel test of either sign. -/
theorem matrixAccepted_nonneg (h : Point d → ℝ) (hb : BB h) :
    0 ≤ ∫ x in {x | M.mass x < r s}, ∫ z,
      massAcceptance M (r s) x (x+z) * (h x * h (x+z)) ∂multivariateGaussian 0 B ∂M.prior := by
  let A := {x | M.mass x < r s}
  let Q := multivariateGaussian 0 B
  let G (p : Point d × Point d) :=
    (if M.mass p.1 < r s then massAcceptance M (r s) p.1 (p.1+p.2) else 0) *
      (h p.1 * h (p.1+p.2))
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hg : BB G := by
    have hy : Measurable (fun p : Point d × Point d => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    have hp := M.p_smooth.continuous.measurable
    refine BB.mul ⟨?_,1,?_⟩ ((hb.comp measurable_fst).mul (hb.comp hy))
    · exact Measurable.ite (hA.preimage measurable_fst)
        (Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
          (measurable_const.min ((hp.comp hy).div (hp.comp measurable_fst))) measurable_const)
        measurable_const
    · intro p
      split
      · obtain ⟨hl,hu⟩ := massAcceptance_mem_Icc M (r s) p.1 (p.1+p.2)
        rwa [abs_of_nonneg hl]
      · simp
  have hi : Integrable G (M.prior.prod Q) :=
    .of_bound hg.meas.aestronglyMeasurable _ (ae_of_all _ hg.bound.choose_spec)
  have he : (∫ p, G p ∂M.prior.prod Q) = ∫ x in A, ∫ z,
      massAcceptance M (r s) x (x+z) * (h x * h (x+z)) ∂Q ∂M.prior := by
    rw [integral_prod _ hi,← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : M.mass x < r s <;> simp [G,A,Set.indicator,hx]
  rw [← he,prior_randomWalk_integral]
  refine (matrixMinDensity_positive M B hB (A.indicator h) (hb.mask hA)).trans_eq
    (integral_congr_ae (ae_of_all _ fun p => ?_))
  dsimp only [G]
  rw [← mul_assoc (M.p p.1),priorDensity_mul_cut_acceptance]
  by_cases hx : M.mass p.1 < r s <;> by_cases hy : M.mass (p.1+p.2) < r s <;>
    simp [A,Set.indicator,hx,hy]

end ParticleReview
