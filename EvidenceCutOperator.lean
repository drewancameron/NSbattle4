module

public import CutoffCell
public import WordContraction
public import EvidenceResponseBounds

/-! # Prior L¹ stability for the physical cut and replacement (C1, 17–21 and 42) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

private theorem attempt_abs_diff (M : Model d) (a : ℝ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hG : ∀ x, |g x| ≤ B) (x : Point d) :
    |attemptTest M a f x - attemptTest M a g x| ≤
      attemptTest M a (fun y => |f y - g y|) x := by
  have hi {v : Point d → ℝ} (hv : Measurable v) {C : ℝ} (hb : ∀ y, |v y| ≤ C) :
      Integrable (fun e => attemptPayoff M a v (x,e)) M.proposal :=
    .of_bound ((measurable_attemptPayoff M a hv).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable C
        (ae_of_all _ fun e => abs_attemptPayoff_le M a hb (x,e))
  have hd (y) : abs |f y - g y| ≤ B + B :=
    (abs_abs _).trans_le ((abs_sub _ _).trans (add_le_add (hB _) (hG _)))
  simp only [attemptTest_eq_integral]
  rw [← integral_sub (hi hf hB) (hi hg hG)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hi hf hB).sub (hi hg hG)).abs (hi (continuous_abs.measurable.comp (hf.sub hg)) hd)
  intro e
  let p := massAcceptance M a x (x+e)
  have hp : p ∈ Icc 0 1 := massAcceptance_mem_Icc ..
  change |(p * f (x+e) + (1-p)*f x) - (p*g (x+e) + (1-p)*g x)| ≤
    p * |f (x+e) - g (x+e)| + (1-p) * |f x - g x|
  rw [show p * f (x+e) + (1-p)*f x - (p*g (x+e) + (1-p)*g x) =
    p*(f (x+e)-g (x+e)) + (1-p)*(f x-g x) by ring]
  simpa only [abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)] using
    abs_add_le (p*(f (x+e)-g (x+e))) ((1-p)*(f x-g x))

/-- C1 (17) at any attempt count. Stationarity propagates the previous error
on the smaller sublevel, and the accepted shell contributes at most once per step. -/
theorem integral_abs_iterate_attemptTest_sub_le (M : Model d) {a c : ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x in {x | M.mass x < a},
      |((attemptTest M a)^[k] f) x - ((attemptTest M c)^[k] f) x| ∂M.prior) ≤
        2 * k * B * (c-a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let F := (attemptTest M a)^[k] f
    let G := (attemptTest M c)^[k] f
    have hF := measurable_iterate_attemptTest M a k hf
    have hG := measurable_iterate_attemptTest M c k hf
    have hB := abs_iterate_attemptTest_le M a k hb
    have hC := abs_iterate_attemptTest_le M c k hb
    let D := fun x => |F x - G x|
    have hD : Measurable D := continuous_abs.measurable.comp (hF.sub hG)
    have hd (x) : |D x| ≤ B+B :=
      (abs_abs _).trans_le ((abs_sub _ _).trans (add_le_add (hB _) (hC _)))
    obtain ⟨hm, hs⟩ := massCellAcceptance_properties M a c
    have hi : Integrable (massCellAcceptance M a c) M.prior :=
      .of_bound hm.aestronglyMeasurable 1
        (ae_of_all _ fun x => (abs_of_nonneg (hs x).1).trans_le (hs x).2)
    have hj : Integrable (attemptTest M a D) M.prior :=
      .of_bound (measurable_attemptTest M a hD).aestronglyMeasurable _
        (ae_of_all _ (abs_attemptTest_le M a hd))
    simp only [Function.iterate_succ_apply']
    calc
      _ ≤ ∫ x in {x | M.mass x < a}, attemptTest M a D x +
          2*B*massCellAcceptance M a c x ∂M.prior := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
          (hj.add (hi.const_mul (2*B))).restrict (ae_of_all _ fun x => ?_)
        exact (abs_sub_le _ (attemptTest M a G x) _).trans (add_le_add
          (attempt_abs_diff M a hF hG hB hC x)
          (abs_attemptTest_sub_le_massCellAcceptance M ⟨le_rfl,hac⟩ ⟨hac,le_rfl⟩ hG hC x))
      _ ≤ 2 * k * B * (c-a) + 2 * B * (c-a) := by
        rw [integral_add hj.restrict (hi.const_mul _).restrict,
          integral_attemptTest_restrict M a hD hd, integral_const_mul]
        exact add_le_add ih (mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hi (ae_of_all _ fun x => (hs x).1)).trans
            (integral_massCellAcceptance_le M ha hac hc))
          (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hb 0))))
      _ = _ := by push_cast; ring

private theorem cut_diff_le (M : Model d) {a c : ℝ} (hac : a ≤ c)
    {f g : Point d → ℝ} (hf : Integrable f M.prior) (hg : Integrable g M.prior)
    {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    (∫ x, |cutTest M a f x - cutTest M c g x| ∂M.prior) ≤
      (∫ x in {x | M.mass x < a}, |f x - g x| ∂M.prior) + B * (c-a) := by
  let S := M.mass ⁻¹' Ico a c
  have hs : MeasurableSet S := M.measurable_mass measurableSet_Ico
  have hA : MeasurableSet {x | M.mass x < a} := measurableSet_lt M.measurable_mass measurable_const
  have hS : M.prior.real S ≤ c-a := by
    unfold S
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    simp [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hac)]
  have hi : Integrable ({y | M.mass y < a}.indicator (fun y => |f y - g y|)) M.prior :=
    (hf.sub hg).abs.indicator hA
  have hj := (integrable_const (μ := M.prior) B).indicator hs
  calc
    _ ≤ ∫ x, {y | M.mass y < a}.indicator (fun y => |f y - g y|) x +
        S.indicator (fun _ => B) x ∂M.prior := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
        (ae_of_all _ fun x => ?_)
      by_cases h : M.mass x < a
      · simp [cutTest, h, h.trans_le hac, S, not_le.mpr h]
      · by_cases t : M.mass x < c <;> simp [cutTest, h, t, S, le_of_not_gt h, hb x]
    _ ≤ _ := by
      rw [integral_add hi hj, integral_indicator hA, integral_indicator hs, setIntegral_const,
        smul_eq_mul, mul_comm (M.prior.real S)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hS ((abs_nonneg _).trans (hb 0)))

/-- C1 (20), including both endpoints of the calibration range. -/
theorem integral_abs_cut_replacementTest_sub_le (M : Model d) {a c : ℝ}
    (ha : a ∈ Icc 0 1) (hc : c ∈ Icc 0 1) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, |cutTest M a (replacementTest M a f) x -
      cutTest M c (replacementTest M c f) x| ∂M.prior) ≤ (1+2*M.T)*B*|a-c| := by
  wlog hac : a ≤ c generalizing a c
  · simpa only [abs_sub_comm c a, abs_sub_comm (cutTest M c _ _)] using
      this hc ha (le_of_not_ge hac)
  have hi (v) : Integrable (replacementTest M v f) M.prior :=
    .of_bound (measurable_iterate_attemptTest M v M.T hf).aestronglyMeasurable B
      (ae_of_all _ (abs_iterate_attemptTest_le M v M.T hb))
  refine (cut_diff_le M hac (hi a) (hi c) (abs_iterate_attemptTest_le M c M.T hb)).trans ?_
  apply (add_le_add (integral_abs_iterate_attemptTest_sub_le M ha.1 hac hc.2 M.T hf hb) le_rfl).trans
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hac)]
  exact le_of_eq (by ring)

/-- C1 (21). The cut and finite walk form a contraction under the full prior. -/
theorem integral_abs_cut_replacementTest_le (M : Model d) {a : ℝ} (ha : a ∈ Icc 0 1)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, |cutTest M a (replacementTest M a f) x| ∂M.prior) ≤ ∫ x, |f x| ∂M.prior :=
  integral_abs_wordOp_le M (.inflow ⟨a,ha⟩) hf hb

/-- Unweighted forcing with an arbitrary physical cut. The quadrature weight
continues to use the true time in C1 (42). -/
def evidenceForcingAtMass (M : Model d) (a : ℝ) : Point d → ℝ :=
  cutTest M a (fun y => replacementTest M a M.likelihood y - M.likelihood y)

theorem integral_abs_evidenceForcingAtMass_sub_le (M : Model d) {a c : ℝ}
    (ha : a ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    (∫ x, |evidenceForcingAtMass M a x - evidenceForcingAtMass M c x| ∂M.prior) ≤
      (2+2*M.T)*|a-c| := by
  wlog hac : a ≤ c generalizing a c
  · simpa only [abs_sub_comm c a, abs_sub_comm (evidenceForcingAtMass M c _)] using
      this hc ha (le_of_not_ge hac)
  have hf := (EvidenceBounds.likelihood M).meas
  have hb (x) : |M.likelihood x| ≤ 1 :=
    (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)
  have hi (v) : Integrable (fun x => replacementTest M v M.likelihood x - M.likelihood x) M.prior :=
    (Integrable.of_bound (measurable_iterate_attemptTest M v M.T hf).aestronglyMeasurable 1
      (ae_of_all _ (abs_iterate_attemptTest_le M v M.T hb))).sub
      (.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hb))
  have hC (x) : |replacementTest M c M.likelihood x - M.likelihood x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_iterate_attemptTest_le M c M.T hb x)
      (hb x)).trans (by norm_num))
  refine (cut_diff_le M hac (hi a) (hi c) hC).trans ?_
  simp only [sub_sub_sub_cancel_right]
  apply (add_le_add (integral_abs_iterate_attemptTest_sub_le M ha.1 hac hc.2 M.T hf hb) le_rfl).trans
  rw [abs_sub_comm a c, abs_of_nonneg (sub_nonneg.mpr hac)]
  exact le_of_eq (by ring)

/-- C1 (42), pointwise in time and uniform in the calibration sample. -/
theorem integral_abs_weighted_evidenceForcing_sub_le (M : Model d) {u a δ : ℝ}
    (hu : 0 ≤ u) (ha : a ∈ Icc 0 1) (hδ : |a - r u| ≤ δ) :
    (∫ x, |r u * evidenceForcingAtMass M a x - r u * evidenceForcing M u x| ∂M.prior) ≤
      r u * (2+2*M.T) * δ := by
  have hr : 0 < r u := Real.exp_pos _
  have hc : r u ∈ Icc 0 1 := ⟨hr.le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)⟩
  simp only [← mul_sub, abs_mul, abs_of_pos hr, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((integral_abs_evidenceForcingAtMass_sub_le M ha hc).trans
    (mul_le_mul_of_nonneg_left hδ (by positivity))) hr.le

end NestedSampling
