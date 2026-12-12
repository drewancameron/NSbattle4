module

public import KernelInvariance
import ProposalDensity

/-! # Joint continuity of the constrained replacement operator -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

theorem ae_proposal_mass_ne (M : Model d) (x : Point d) (a : ℝ) :
    ∀ᵐ e ∂M.proposal, M.mass (x + e) ≠ a := by
  have hac : (volume : Measure (Point d)) ≪ M.prior :=
    withDensity_absolutelyContinuous' M.p_smooth.continuous.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (M.p_pos y)).ne')
  have h : M.prior (M.mass ⁻¹' {a}) = 0 := by
    rw [← Measure.map_apply M.continuous_mass.measurable (measurableSet_singleton a), M.map_mass]
    exact measure_singleton _
  exact measure_eq_zero_iff_ae_notMem.mp (M.toSamplerData.proposal_absolutelyContinuous
    ((measure_preimage_add volume x (M.mass ⁻¹' {a})).trans (hac h)))

/-- G3.20 for a single attempt. A sequence of uniformly bounded Borel
payoffs may converge merely pointwise, including at a physical boundary seed. -/
theorem tendsto_attemptTest_pointwise (M : Model d) {a : ℕ → ℝ} {v : ℝ}
    (ha : Tendsto a atTop (𝓝 v)) {g : ℕ → Point d → ℝ} {f : Point d → ℝ}
    (hg : ∀ j, Measurable (g j)) {B : ℝ} (hb : ∀ j x, |g j x| ≤ B)
    (hlim : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x))) (x : Point d) :
    Tendsto (fun j => attemptTest M (a j) (g j) x) atTop (𝓝 (attemptTest M v f x)) := by
  simp only [attemptTest_eq_integral]
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro j
    exact ((measurable_attemptPayoff M (a j) (hg j)).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun e => abs_attemptPayoff_le M (a j) (hb j) (x,e)
  · filter_upwards [ae_proposal_mass_ne M x v] with e he
    have hα : Tendsto (fun j => massAcceptance M (a j) x (x+e)) atTop
        (𝓝 (massAcceptance M v x (x+e))) := by
      rcases lt_or_gt_of_ne he with h | h
      · apply tendsto_nhds_of_eventually_eq
        filter_upwards [ha.eventually_const_lt h] with j hj
        simp [massAcceptance,h,hj]
      · apply tendsto_nhds_of_eventually_eq
        filter_upwards [ha.eventually_lt_const h] with j hj
        simp [massAcceptance,h.not_gt,hj.not_gt]
    exact (hα.mul (hlim (x+e))).add ((tendsto_const_nhds.sub hα).mul (hlim x))

/-- G3.20 through the full finite replacement walk, with the same cutoff
used for each of its attempts. -/
theorem tendsto_replacementTest_pointwise (M : Model d) {a : ℕ → ℝ} {v : ℝ}
    (ha : Tendsto a atTop (𝓝 v)) {g : ℕ → Point d → ℝ} {f : Point d → ℝ}
    (hg : ∀ j, Measurable (g j)) {B : ℝ} (hb : ∀ j x, |g j x| ≤ B)
    (hlim : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x))) (x : Point d) :
    Tendsto (fun j => replacementTest M (a j) (g j) x) atTop (𝓝 (replacementTest M v f x)) := by
  have h (k : ℕ) : ∀ y, Tendsto (fun j => (attemptTest M (a j))^[k] (g j) y)
      atTop (𝓝 ((attemptTest M v)^[k] f y)) := by
    induction k with
    | zero => exact hlim
    | succ k ih =>
      simpa only [Function.iterate_succ_apply'] using tendsto_attemptTest_pointwise M ha
        (fun j => measurable_iterate_attemptTest M (a j) k (hg j))
        (fun j => abs_iterate_attemptTest_le M (a j) k (hb j)) ih
  exact h M.T x

/-- One attempt preserves joint continuity for uniformly bounded families of tests. -/
theorem continuous_attemptTest_joint (M : Model d) {F : ℝ → Point d → ℝ}
    (hf : Continuous (fun z : ℝ × Point d => F z.1 z.2))
    {C : ℝ} (hb : ∀ a x, |F a x| ≤ C) :
    Continuous (fun z : ℝ × Point d => attemptTest M z.1 (F z.1) z.2) := by
  simp only [attemptTest_eq_integral]
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_of_dominated (bound := fun _ => C)
  · apply Eventually.of_forall
    intro w
    have hF : Continuous (F w.1) := hf.comp (continuous_const.prodMk continuous_id)
    exact ((measurable_attemptPayoff M w.1 hF.measurable).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun w => ae_of_all _ fun e => by
      simpa only [Real.norm_eq_abs] using abs_attemptPayoff_le M w.1 (hb w.1) (w.2,e)
  · exact integrable_const _
  · filter_upwards [ae_proposal_mass_ne M z.2 z.1] with e he
    have hy : Continuous (fun w : ℝ × Point d => w.2 + e) := continuous_snd.add continuous_const
    have hm := M.continuous_mass.comp hy
    have hα : ContinuousAt (fun w : ℝ × Point d => massAcceptance M w.1 w.2 (w.2 + e)) z := by
      rcases lt_or_gt_of_ne he with hl | hg
      · have h : ContinuousAt (fun w : ℝ × Point d => min 1 (M.p (w.2 + e) / M.p w.2)) z :=
          (continuous_const.min (((M.p_smooth.continuous.comp hy).div
          (M.p_smooth.continuous.comp continuous_snd) (fun w => (M.p_pos w.2).ne')))).continuousAt
        apply h.congr_of_eventuallyEq
        filter_upwards [hm.continuousAt.eventually_lt continuous_fst.continuousAt hl] with w hw
        exact ite_eq_left (show M.mass (w.2 + e) < w.1 from hw)
      · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [continuous_fst.continuousAt.eventually_lt hm.continuousAt hg] with w hw
        exact ite_eq_right (show ¬ M.mass (w.2 + e) < w.1 from hw.not_gt)
    exact (hα.mul (hf.comp (continuous_fst.prodMk hy)).continuousAt).add
      ((continuousAt_const.sub hα).mul hf.continuousAt)

/-- Every finite iterate is jointly continuous in its cutoff and physical seed. -/
theorem continuous_iterate_attemptTest_joint (M : Model d) (k : ℕ) {f : Point d → ℝ}
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Continuous (fun z : ℝ × Point d => ((attemptTest M z.1)^[k] f) z.2) := by
  induction k with
  | zero => exact hf.comp continuous_snd
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using
      continuous_attemptTest_joint M ih (fun a => abs_iterate_attemptTest_le M a k hb)

/-- Joint continuity includes seeds tied at the cutoff and the initial cutoff one. -/
theorem continuous_replacementTest_joint (M : Model d) {f : Point d → ℝ}
    (hf : Continuous f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Continuous (fun z : ℝ × Point d => replacementTest M z.1 f z.2) :=
  continuous_iterate_attemptTest_joint M M.T hf hb

/-- The replacement prediction as a bounded continuous test of cutoff and seed. -/
def replacementJointTest (M : Model d) (f : Point d →ᵇ ℝ) : (ℝ × Point d) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_replacementTest_joint M
    f.continuous f.norm_coe_le_norm) ‖f‖ fun z =>
      abs_iterate_attemptTest_le M z.1 M.T f.norm_coe_le_norm z.2

@[simp] theorem replacementJointTest_apply (M : Model d) (f : Point d →ᵇ ℝ)
    (a : ℝ) (x : Point d) :
    replacementJointTest M f (a, x) = replacementTest M a f x := rfl

end NestedSampling
