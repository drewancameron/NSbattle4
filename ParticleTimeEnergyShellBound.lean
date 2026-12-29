module

public import ParticleTimeEnergyPacking
public import ParticleTimeEnergyProfile
import SpatialEnvelope
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Uniform proposal control from short exits in finitely many directions

Intersect the shell with a ball in increment space. Disjoint translates
control the volume of this intersection. A first moment controls the
remainder, independently of the current location of the walk.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {E : Point d → ℝ}

private theorem energy_local_prob {A : Set (Point d)} (hm : MeasurableSet A)
    (hfin : volume A ≠ ⊤) :
    M.proposal.real A ≤ (M.toSamplerData.proposalDensityBound:ℝ) * volume.real A := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume := (integrable_indicator_iff hm).mpr (integrableOn_const hfin)
  have h := M.toSamplerData.integral_translated_proposal_le
    (measurable_const.indicator hm) (indicator_nonneg (fun _ _ => zero_le_one)) hi 0
  have hl : (∫ g, f g ∂M.toSamplerData.proposal) = M.proposal.real A := integral_indicator_one hm
  have hr : (∫ g, f g) = volume.real A := integral_indicator_one hm
  simp only [zero_add] at h
  rw [hl,hr] at h
  exact h

theorem meshEnergyShell_of_exits (hcv : ConvexOn ℝ univ E) (hm : Measurable E)
    {s : Finset (Point d)} (hs : ∀ v ∈ s, ‖v‖ ≤ 1) {C b : ℝ}
    (hC : 0 < C) (hb : 0 < b)
    (hexit : ∀ e w : ℝ, 2 ≤ e → 1 ≤ w → w ≤ e/2 →
      ∀ y : Point d, E y ∈ Icc (e-w) (e+w) →
        ∃ v ∈ s, e+w < E (y + (C*w/e^b) • v)) :
    MeshEnergyShell M E := by
  let Q := (M.toSamplerData.proposalDensityBound:ℝ)
  let V := volume.real (ball (0 : Point d) 1)
  let m := ∫ g, ‖g‖ ∂M.proposal
  let D := Q*s.card*C*2^d*V
  have hQ : 0 ≤ Q := NNReal.coe_nonneg _
  have hV : 0 ≤ V := measureReal_nonneg
  have hm₀ : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hd : 0 ≤ D := by unfold D; positivity
  let α := b/((d:ℝ)+1)
  have hα : 0 < α := by unfold α; positivity
  refine ⟨D+m+1,2*α,by positivity,by positivity,?_⟩
  intro e w he hw hw' x
  have he' : 0 < e := zero_lt_one.trans_le he
  let R := e^α
  have hR : 1 ≤ R := one_le_rpow he hα.le
  have hR' := zero_lt_one.trans_le hR
  have hr : R^(d+1) = e^b := by
    rw [← rpow_natCast,← rpow_mul he'.le,Nat.cast_add,Nat.cast_one]
    unfold α
    rw [div_mul_cancel₀ _ (by positivity : (d:ℝ)+1 ≠ 0)]
  have hroot : (sqrt e)^(2*α) = R := by
    rw [sqrt_eq_rpow,← rpow_mul he'.le,show (1:ℝ)/2*(2*α) = α by ring]
  let A := {g : Point d | ‖g‖ ≤ R ∧ E (x+g) ∈ Icc (e-w) (e+w)}
  have hA : MeasurableSet A := (measurableSet_le measurable_norm measurable_const).inter
    ((hm.comp (measurable_const_add x)) measurableSet_Icc)
  have hfin : volume A ≠ ⊤ := by
    refine measure_ne_top_of_subset (s := closedBall 0 R) ?_ measure_closedBall_lt_top.ne
    exact fun g hg => mem_closedBall_zero_iff.mpr hg.1
  have ha : M.proposal.real A ≤ D*w/R := by
    have ht : 0 < C*w/e^b := div_pos (mul_pos hC (zero_lt_one.trans_le hw)) (by positivity)
    have hv := time_energy_packing hcv hm hs ht (hexit e w (by linarith only [hw,hw']) hw hw') x hR
    have hr' : (R+1)^d ≤ (2*R)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hR]) _
    refine (energy_local_prob M hA hfin).trans (le_trans
      (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hr' hV) (mul_nonneg (Nat.cast_nonneg _) ht.le))) hQ) ?_)
    rw [← hr,pow_succ,mul_pow]
    unfold D
    exact le_of_eq (by field_simp; ring)
  have hmi : Integrable (fun g => ‖g‖) M.proposal := by
    change Integrable (fun g => ‖g‖) (multivariateGaussian (0 : Point d) M.S)
    exact IsGaussian.integrable_id.norm
  have ht : M.proposal.real {g | R ≤ ‖g‖} ≤ m/R :=
    (le_div_iff₀' hR').mpr (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all M.proposal fun g => norm_nonneg g) hmi R)
  rw [hroot]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans ((add_le_add ha ht).trans ?_))
  · intro g hg
    exact (le_total ‖g‖ R).imp_left (fun hl => ⟨hl,hg⟩)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [le_mul_of_one_le_right hm₀ hw,hw]) hR'.le

end ParticleReview.Shrinking
