module

public import ParticleResponseInterchange
public import ParticleSupportedEquation
public import ParticleSupportedMean
import all MarkedAnchorTimeMesh

/-! # G3. The historical correction for an exact completed total

Only the part of the response in excess of the exponentially weighted
mark is tested on historical occurrences. Its first-time equation has a
subtraction at the parent. The two terms use the same strict cut.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {s v t C : ℝ} {g : Point d → ℝ}

def totalTail (t : ℝ) (g : Point d → ℝ) (s : ℝ) (x : Point d) :=
  totalCurve S t g s x - r s * g x

theorem totalTail_eq (hst : s ≤ t) (g : Point d → ℝ) (x : Point d) :
    totalTail S t g s x = ∫ u in Ioo s t, totalIntegrand S g s u x := by
  rw [totalTail,totalCurve_eq S hst,add_sub_cancel_left]

theorem totalTail_terminal (t : ℝ) (g : Point d → ℝ) : totalTail S t g t = fun _ => 0 := by
  funext x
  simp [totalTail_eq S le_rfl]

theorem measurable_totalTail (hg : Measurable g) (hs : 0 ≤ s) (hst : s ≤ t) :
    Measurable (totalTail S t g s) :=
  (measurable_totalCurve S hg hs hst).sub (hg.const_mul _)

private theorem forcing_zero (g : Point d → ℝ) (u : ℝ) (x : Point d) (hx : r u ≤ M.mass x) :
    totalForcing S g u x = 0 := ite_eq_right hx.not_gt

private theorem integral_forcing_zero (hrev : S.Reversible)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) (v : ℝ) :
    (∫ x, totalForcing S g v x ∂M.prior) = 0 := by
  have h := fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) v hg hb
  rw [fluidLiveMean_eq_setIntegral,fluidLiveMean_eq_setIntegral] at h
  have hp := (div_left_inj' (show r v ≠ 0 from (Real.exp_pos _).ne')).mp h
  have hi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable C (ae_of_all _ hb)
  have hj : Integrable (refreshProduct M S.moves (r v) g) M.prior :=
    .of_bound (measurable_refreshProduct M S.moves S.markov_moves _ hg).aestronglyMeasurable C
      (ae_of_all _ (abs_refreshProduct_le M S.moves S.markov_moves _ hb))
  change (∫ x, {x | M.mass x < r v}.indicator
    (fun y => refreshProduct M S.moves (r v) g y - g y) x ∂M.prior) = 0
  rw [integral_indicator (measurableSet_lt M.measurable_mass measurable_const),
    integral_sub hj.integrableOn hi.integrableOn,hp,sub_self]

/-- The constrained mean of the response is precisely the scalar that the
survivor mean estimates at the event time. -/
theorem fluidLiveMean_totalCurve (hrev : S.Reversible) (hs : 0 ≤ s) (hst : s ≤ t)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    fluidLiveMean M s (totalCurve S t g s) = r s * fluidLiveMean M s g := by
  let μ := M.prior.restrict {x | M.mass x < r s}
  have he (v) (hv : v ∈ Ioo s t) : (∫ x, totalIntegrand S g s v x ∂μ) = 0 := by
    let f := refreshBackward M S.moves s v (totalForcing S g v)
    have hf : {x | M.mass x < r s}.indicator f = f := by
      funext x
      by_cases hx : M.mass x < r s
      · exact indicator_of_mem (s := {x | M.mass x < r s}) hx f
      · exact (indicator_of_notMem (s := {x | M.mass x < r s}) hx f).trans
          (backward_eq_zero_of_mass_ge S hs hv.1.le (forcing_zero S g v) x (le_of_not_gt hx)).symm
    change (∫ x in {x | M.mass x < r s}, r v * f x ∂M.prior) = 0
    rw [integral_const_mul,← integral_indicator (measurableSet_lt M.measurable_mass measurable_const),
      hf]
    unfold f
    rw [integral_backward_supported S hrev hs hv.1.le (forcing_zero S g v)
      (measurable_totalForcing_at S hg v) (abs_totalForcing_le S hb v),
      integral_forcing_zero S hrev hg hb,mul_zero,mul_zero]
  rw [fluidLiveMean_eq_setIntegral,fluidLiveMean_eq_setIntegral,
    (integral_totalCurve S μ hs hst hg hb).2,
    setIntegral_eq_zero_of_forall_eq_zero he, add_zero, integral_const_mul,mul_div_assoc]

/-- The drift of a corrected historical response. -/
def totalTailStep (t : ℝ) (g : Point d → ℝ) (s : ℝ) (x : Point d) :=
  supportedStep S s (totalCurve S t g s) x - cutTest M (r s) (fun y => r s * g y) x

private def nestedResponse (g : Point d → ℝ) (x : Point d) (v u : ℝ) :=
  r u * supportedStep S v (refreshBackward M S.moves (max 0 v) u (totalForcing S g u)) x

private theorem measurable_response_eval {A : Type*} [MeasurableSpace A]
    (hg : Measurable g) {v u : A → ℝ} {x : A → Point d}
    (hv : Measurable v) (hu : Measurable u) (hx : Measurable x) :
    Measurable (fun p => refreshBackward M S.moves (max 0 (v p)) (u p)
      (totalForcing S g (u p)) (x p)) := by
  apply measurable_refreshBackward_param M S.moves S.markov_moves
    (measurable_const.max hv) hu (fun _ => le_max_left ..) hx
    (f := fun p => totalForcing S g (u p))
  exact (measurable_totalForcing S hg).comp (f := fun p : A × Point d => (u p.1,p.2))
    ((hu.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_kernel_eval {F : ℝ × ℝ → Point d → ℝ}
    (hm : Measurable (Function.uncurry F)) (x : Point d) :
    Measurable (fun p : ℝ × ℝ => r p.2 * supportedStep S p.1 (F p) x) := by
  have hr : Measurable (fun p : ℝ × ℝ => r p.2) := Real.measurable_exp.comp measurable_snd.neg
  have hs : Measurable (fun p : ℝ × ℝ => r p.1) := Real.measurable_exp.comp measurable_fst.neg
  exact hr.mul (Measurable.ite (measurableSet_lt measurable_const hs)
      (measurable_refreshProduct_eval M S.moves S.markov_moves hs measurable_const hm) measurable_const)

private theorem measurable_nestedResponse (hg : Measurable g) (x : Point d) :
    Measurable (Function.uncurry (nestedResponse S g x)) := by
  let F := fun p : ℝ × ℝ => refreshBackward M S.moves (max 0 p.1) p.2 (totalForcing S g p.2)
  have hm : Measurable (Function.uncurry F) :=
    measurable_response_eval S hg (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst) measurable_snd
  exact measurable_kernel_eval S hm x

private theorem nestedResponse_bound (hb : ∀ x, |g x| ≤ C) (x : Point d)
    (v u : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) : |nestedResponse S g x v u| ≤ 2*C := by
  have hC := (abs_nonneg _).trans (hb x)
  rw [nestedResponse,max_eq_right hv, abs_mul,abs_of_pos (show 0 < r u from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (abs_supportedStep_le S v
    (abs_backward_supported_le S hv hvu (forcing_zero S g u) (abs_totalForcing_le S hb u)) x)
    (show 0 ≤ r u from (Real.exp_pos _).le)).trans ?_
  rw [mul_left_comm,r,← Real.exp_add,show -u + (u - v) = -v by ring]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))

private theorem tailStep_eq (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    totalTailStep S t g s x =
      r s * totalForcing S g s x + ∫ u in Ioo s t, nestedResponse S g x s u := by
  obtain ⟨μ,hμ,e⟩ := supportedStep_measure S s x
  have h1 := e (totalCurve S t g s) (measurable_totalCurve S hg hs hst) _
    (abs_totalCurve_le S hb hs hst)
  have h2 := e g hg C hb
  have h3 : (∫ u in Ioo s t, ∫ y, totalIntegrand S g s u y ∂μ) =
      ∫ u in Ioo s t, nestedResponse S g x s u := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have hm := (refreshBackwardRegular_of_model M S.moves S.markov_moves t _
      (measurable_totalForcing_at S hg u) ⟨_,abs_totalForcing_le S hb u⟩ s u hs hu.1.le hu.2.le).1
    simp only [totalIntegrand,nestedResponse,max_eq_right hs,integral_const_mul,
      e _ hm _ (S.abs_backward_le_exp hs hu.1.le (abs_totalForcing_le S hb u))]
  rw [totalTailStep,h1,(integral_totalCurve S μ hs hst hg hb).2,h3,
    integral_const_mul,← h2]
  unfold supportedStep totalForcing cutTest
  split <;> ring

private theorem tail_eq_step (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (hs : 0 ≤ s) (hst : s ≤ t) (x : Point d) :
    IntegrableOn (fun v => totalTailStep S t g v x) (Ioo s t) ∧
    totalTail S t g s x = ∫ v in Ioo s t, totalTailStep S t g v x := by
  let A := nestedResponse S g x
  let G := fun v => r v * totalForcing S g v x
  have hC := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ((abs_nonneg _).trans (hb x))
  have hm : Measurable (Function.uncurry A) := measurable_nestedResponse S hg x
  have hG : IntegrableOn G (Ioo s t) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (((Real.measurable_exp.comp measurable_id.neg).mul ((measurable_totalForcing S hg).comp
        (measurable_id.prodMk (measurable_const (a := x))))).aestronglyMeasurable) (2*C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < r u from Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hs.trans hu.1.le)))).trans (abs_totalForcing_le S hb u x)
  have hi : IntegrableOn (fun v => ∫ u in Ioo v t, A v u) (Ioo s t) := by
    let ν := volume.restrict (Ioo s t)
    have : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioo]⟩
    let F v := (Ioi v).indicator (A v)
    have hF : Measurable (Function.uncurry F) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hm measurable_const
    have hprod : Integrable (Function.uncurry F) (ν.prod ν) := by
      apply Integrable.of_bound hF.aestronglyMeasurable (2*C)
      filter_upwards [Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae
        (ae_restrict_mem measurableSet_Ioo)] with p hp
      by_cases h : p.1 < p.2
      · simpa [Function.uncurry,F,A,h] using nestedResponse_bound S hb x p.1 p.2 (hs.trans hp.1.le) h.le
      · simp [Function.uncurry,F,h,hC]
    apply hprod.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have he : Ioi v ∩ Ioo s t = Ioo v t := by
      ext z
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hv.1.trans h.1,h.2⟩⟩
    change (∫ u, (Ioi v).indicator (A v) u ∂ν) = _
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he]
  have he : EqOn (fun v => totalTailStep S t g v x)
      (fun v => G v + ∫ u in Ioo v t, A v u) (Ioo s t) :=
    fun v hv => tailStep_eq S hg hb (hs.trans hv.1.le) hv.2.le x
  refine ⟨(hG.add hi).congr_fun he.symm measurableSet_Ioo,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo he,integral_add hG hi,
    ← triangle_swap hC hs t hm (nestedResponse_bound S hb x),
    totalTail_eq S hst,← sub_eq_iff_eq_add',← integral_sub (integrableOn_totalIntegrand S hg hb hs t x) hG]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  dsimp only [totalIntegrand,G]
  rw [backward_supported_eq_first S hs hu.1.le (forcing_zero S g u)
    (measurable_totalForcing_at S hg u) (abs_totalForcing_le S hb u),
    mul_add,add_sub_cancel_left,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun v hv => by
    simp only [A,nestedResponse,max_eq_right (hs.trans hv.1.le)]

/-- First-time equation on any cell, including a zero-width one. -/
theorem totalTail_cell (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (hs : 0 ≤ s) (hsv : s ≤ v) (hv : v ≤ t) (x : Point d) :
    IntegrableOn (fun z => totalTailStep S t g z x) (Ioo s v) ∧
    totalTail S t g s x - totalTail S t g v x =
      ∫ z in Ioo s v, totalTailStep S t g z x := by
  obtain ⟨hi,he⟩ := tail_eq_step S hg hb hs (hsv.trans hv) x
  obtain ⟨hj,hf⟩ := tail_eq_step S hg hb (hs.trans hsv) hv x
  have hk := hi.mono_set (Ioo_subset_Ioo_right hv)
  refine ⟨hk,?_⟩
  rw [he,hf,sub_eq_iff_eq_add]
  simpa only [intervalIntegral.integral_of_le hsv,intervalIntegral.integral_of_le hv,
    intervalIntegral.integral_of_le (hsv.trans hv),integral_Ioc_eq_integral_Ioo]
    using (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsv).mpr hk)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv).mpr hj)).symm

end ParticleReview
