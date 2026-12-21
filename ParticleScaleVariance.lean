module

public import ParticleScaleEquation
public import ParticleScaleMean
public import ParticleExcess
import all ParticleExcess
import all ParticleProductRule

/-! # The variance equation for time-dependent deterministic schedules

Use the weighted product rule at a fixed point and then integrate under
the prior. The exceptional times may depend on that point. The proof
requires no differentiation with respect to the schedule parameter. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling EvidenceBounds
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : ℝ → RefreshSchedule M)
  (hm : ScaleMeasurable S) {b s t : ℝ}

include hm

theorem scaleResponse_bb (hst : s ≤ t) : BB (scaleResponse S s t) :=
  ⟨(measurable_scaleResponse S hm t).comp (measurable_const.prodMk measurable_id),
    _, abs_scaleResponse_le S hst⟩

private theorem scale_primitive (ht : 0 ≤ t) (htb : t ≤ b) (x : Point d) :
    let A u := scaleResponse S u b x
    let F u := supportedStep (S u) u (scaleResponse S u b) x
    IntervalIntegrable F volume 0 t ∧
      ∀ u ∈ Icc 0 t, A u = A 0 - ∫ v in 0..u, F v := by
  intro A F
  have hi (u) (hu : u ≤ b) : IntervalIntegrable F volume u b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mpr (integrableOn_scaleStep S hm u b x)
  have h0 := hi 0 (ht.trans htb)
  have he (u) (hu : 0 ≤ u) (hub : u ≤ b) :
      A u = cutTest M (r b) (fun _ => 1) x + ∫ v in u..b, F v := by
    rw [intervalIntegral.integral_of_le hub, integral_Ioc_eq_integral_Ioo]
    exact scaleResponse_eq_first S hm hu hub x
  refine ⟨h0.trans (hi t htb).symm, fun u hu => ?_⟩
  have hub := hu.2.trans htb
  rw [he u hu.1 hub, he 0 le_rfl (ht.trans htb),
    ← intervalIntegral.integral_add_adjacent_intervals (h0.trans (hi u hub).symm) (hi u hub)]
  ring

private theorem scale_product (ht : 0 ≤ t) (htb : t ≤ b) (x : Point d) :
    let w u := scaleResponse S u b
    (∫ u in Ioo 0 t, pairDerivative (S u) u (w u) (w u) x) =
      Real.exp t * (w t x * w t x) - w 0 x * w 0 x := by
  intro w
  obtain ⟨hi,he⟩ := scale_primitive S hm ht htb x
  exact weighted_product (A := fun u => w u x) (B := fun u => w u x) ht hi hi he he

private theorem scale_integrability (ht : 0 ≤ t) (htb : t ≤ b) :
    let w u := scaleResponse S u b
    IntegrableOn (scaleVar S b) (Ioo 0 t) ∧
    Integrable (fun p : ℝ × Point d => pairDerivative (S p.1) p.1 (w p.1) (w p.1) p.2)
      ((volume.restrict (Ioo 0 t)).prod M.prior) := by
  intro w
  let u (v : ℝ) := max 0 (min t v)
  have hu : Measurable u := measurable_const.max (measurable_const.min measurable_id)
  have hu0 v : 0 ≤ u v := le_max_left ..
  have hut v : u v ≤ t := max_le ht (min_le_left ..)
  have he v (hv : v ∈ Ioo 0 t) : u v = v :=
    (congrArg (max 0) (min_eq_right hv.2.le)).trans (max_eq_right hv.1.le)
  have hw (v x) : |w (u v) x| ≤ Real.exp b :=
    (abs_scaleResponse_le S ((hut v).trans htb) x).trans
      (Real.exp_le_exp.mpr (sub_le_self _ (hu0 v)))
  have hA : BB (fun p : ℝ × Point d => w (u p.1) p.2) :=
    ⟨(measurable_scaleResponse S hm b).comp ((hu.comp measurable_fst).prodMk measurable_snd),
      _,fun p => hw _ _⟩
  have hK : BB (fun p : ℝ × Point d =>
      supportedStep (S (u p.1)) (u p.1) (w (u p.1)) p.2) :=
    ⟨(measurable_scaleStep S hm b).comp ((hu.comp measurable_fst).prodMk measurable_snd),
      _,fun p => abs_supportedStep_le _ _ (hw p.1) p.2⟩
  have hE : BB (fun p : ℝ × Point d => Real.exp (u p.1)) :=
    ⟨Real.measurable_exp.comp (hu.comp measurable_fst),Real.exp t,fun p =>
      (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (hut p.1))⟩
  constructor
  · obtain ⟨h,C,hC⟩ := ((hA.mul hA).fluid M hu hut).sub (.const 1)
    apply (Integrable.of_bound h.aestronglyMeasurable C (ae_of_all _ hC)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    simp only [he v hv,w,scaleVar]
  · obtain ⟨h,C,hC⟩ := hE.mul (((hA.mul hA).sub (hA.mul hK)).sub (hA.mul hK))
    apply (Integrable.of_bound h.aestronglyMeasurable C (ae_of_all _ hC)).congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioo)] with p hp
    simp only [he p.1 hp,pairDerivative]

private theorem scale_integrated (hrev : ∀ u, (S u).Reversible)
    (ht : 0 ≤ t) (htb : t ≤ b) :
    let L u := scaleVar S b u - 2 * scalePair S b u - 1
    IntegrableOn L (Ioo 0 t) ∧
      (∫ u in Ioo 0 t, L u) = scaleVar S b t - scaleVar S b 0 := by
  intro L
  let w u := scaleResponse S u b
  let D u := pairDerivative (S u) u (w u) (w u)
  have hi : Integrable (Function.uncurry D) ((volume.restrict (Ioo 0 t)).prod M.prior) :=
    (scale_integrability S hm ht htb).2
  have he : EqOn (fun u => ∫ x, D u x ∂M.prior) L (Ioo 0 t) := by
    intro u hu
    have hub := hu.2.le.trans htb
    obtain ⟨hw,C,hC⟩ := scaleResponse_bb S hm hub
    have hz := scaleResponse_eq_zero S hu.1.le hub
    have hd := integral_pairDerivative (S u) (hrev u) hz hz hw hw hC hC
    rw [splitCov,testCov,testCov,fluidLiveMean_refreshProduct M _ (S u).markov_moves
      ((S u).reversible_moves (hrev u)) u hw hC,fluidLiveMean_scaleResponse S hm hrev hu.1.le hub] at hd
    change (∫ x, pairDerivative (S u) u (scaleResponse S u b) (scaleResponse S u b) x ∂M.prior) = _
    rw [hd]
    unfold L scaleVar scalePair
    ring
  have hww (u) (hu : u ≤ b) : Integrable (fun x => w u x * w u x) M.prior := by
    obtain ⟨hw,C,hC⟩ := (scaleResponse_bb S hm hu).mul (scaleResponse_bb S hm hu)
    exact .of_bound hw.aestronglyMeasurable C (ae_of_all _ hC)
  refine ⟨hi.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono he),?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo he,integral_integral_swap hi]
  unfold scaleVar
  rw [sub_sub_sub_cancel_right,fluid_pair (scaleResponse_eq_zero S ht htb),
    fluid_zero,← integral_const_mul,← integral_sub ((hww t htb).const_mul _) (hww 0 (ht.trans htb))]
  exact integral_congr_ae (ae_of_all _ (scale_product S hm ht htb))

omit hm in
theorem scaleVar_terminal (hb : 0 ≤ b) : scaleVar S b b = 0 := by
  have he : (fun x => cutTest M (r b) (fun _ => 1) x *
      cutTest M (r b) (fun _ => 1) x) = cutTest M (r b) (fun _ => 1) := by
    funext x
    unfold cutTest
    split <;> norm_num
  rw [scaleVar,scaleResponse_terminal,he,mean_cut,fluidLiveMean_one M hb,sub_self]

theorem scaleVar_integrals (hrev : ∀ u, (S u).Reversible) (hb : 0 ≤ b) :
    IntegrableOn (scaleVar S b) (Ioo 0 b) ∧ IntegrableOn (scalePair S b) (Ioo 0 b) ∧
    ∀ s ∈ Icc 0 b, scaleVar S b s =
      ∫ u in Ioo s b, 1 + 2 * scalePair S b u - scaleVar S b u := by
  let L u := scaleVar S b u - 2 * scalePair S b u - 1
  have hv := (scale_integrability S hm hb le_rfl).1
  obtain ⟨hi,he⟩ := scale_integrated S hm hrev hb le_rfl
  refine ⟨hv,?_,fun s hs => ?_⟩
  · have hc : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 b) := integrableOn_const (by simp)
    refine (((hv.sub hi).sub hc).const_mul (1/2:ℝ)).congr (ae_of_all _ fun u => ?_)
    simp only [Pi.sub_apply]
    ring
  · have h := (scale_integrated S hm hrev hs.1 hs.2).2
    rw [scaleVar_terminal S hb] at he
    have h₁ : IntervalIntegrable L volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1).mpr
        (hi.mono_set (Ioo_subset_Ioo le_rfl hs.2))
    have h₂ : IntervalIntegrable L volume s b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2).mpr
        (hi.mono_set (Ioo_subset_Ioo hs.1 le_rfl))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
    rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hadd
    rw [show (fun u => 1 + 2 * scalePair S b u - scaleVar S b u) = (fun u => -L u) by
      funext u; unfold L; ring,integral_neg]
    change (∫ u in Ioo 0 s, L u) = _ at h
    change (∫ u in Ioo 0 b, L u) = _ at he
    linarith only [h,he,hadd]

end ParticleReview
