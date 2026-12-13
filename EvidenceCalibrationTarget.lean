module

public import EvidenceCalibrationCDF
public import EvidenceFittedVariance
public import EvidenceFittedResponse

/-! # The scalar C1 noiseless target on the independent calibration law -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d m k l : ℕ} {A : Type*} [MeasurableSpace A]

theorem measurable_massCutVariance (M : Model d) {a : A → ℝ} (ha : Measurable a)
    {F : A → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun y => testCov (massCutMean M (a y)) (F y) (F y)) := by
  have hm := measurable_massCutMean M ha hF
  have h2 := measurable_massCutMean M ha (F := fun y x => F y x * F y x) (hF.mul hF)
  exact h2.sub (hm.mul hm)

/-- Measurability of C1 (56) as the fitting data vary. -/
theorem measurable_fittedEvidenceVarianceTarget (M : Model d) (H : ℝ)
    {a : A → ℝ → ℝ} (ha : Measurable (Function.uncurry a))
    {F : A → ℝ → Point d → ℝ}
    (hF : Measurable (Function.uncurry (Function.uncurry F))) :
    Measurable (fun y => fittedEvidenceVarianceTarget M H (a y) (F y)) := by
  have h0 : Measurable (Function.uncurry (fun y x => F y 0 x)) :=
    hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hi := measurable_massCutVariance M (a := fun _ => 1) measurable_const h0
  rw [show massCutMean M 1 = fun f => ∫ x, f x ∂M.prior from funext (massCutMean_one M)] at hi
  have hw := measurable_massCutVariance M ha hF
  exact hi.add (hw.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 H))).measurable

/-- Lipschitz constant in C1 (61) for the evidence coordinate alone. -/
def calibrationVarianceConstant (M : Model d) (H : ℝ) : ℝ :=
  let B := 1 + H
  let C := H * ((2 + 2 * (M.T : ℝ)) + H * (1 + 2 * M.T))
  4 * B * C + H * ((4 * B * C + 6 * B^2) / r H)

private theorem measurable_fit_curve (M : Model d) {X : A → Fin m → Point d}
    (hX : Measurable X) :
    Measurable (Function.uncurry (fun y s => fittedMass M (X y) (r s))) :=
  measurable_fittedMass M (hX.comp measurable_fst) (by unfold r; fun_prop)

/-- C1 (56) for the scalar evidence, conditional on the calibration points.
The initial and birth contributions use the same fitted mass curve. -/
def calibratedEvidenceVariance (M : Model d) (H : ℝ) (X : Fin m → Point d) : ℝ :=
  let a := fun s => fittedMass M X (r s)
  fittedEvidenceVarianceTarget M H a (fun s => curveEvidenceResponse M a s H)

theorem measurable_calibratedEvidenceVariance (M : Model d) (H : ℝ) :
    Measurable (calibratedEvidenceVariance (m := m) M H) := by
  refine measurable_fittedEvidenceVarianceTarget M H (measurable_fit_curve M measurable_id)
    (F := fun (X : Fin m → Point d) s => curveEvidenceResponse M
      (fun u => fittedMass M X (r u)) s H) ?_
  exact measurable_curveEvidenceResponse_param M
    (measurable_fit_curve M (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) measurable_const measurable_snd

/-- C1 (61) on every calibration sample with positive interior fitted masses. -/
theorem calibratedEvidenceVariance_sub_bound (M : Model d) (tests : Tests M k l)
    {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) (X : Fin m → Point d)
    (hpos : ∀ a : ℝ, 0 < a → 0 < fittedMass M X a)
    (hfit : ∀ a ∈ Icc (0 : ℝ) 1, |fittedMass M X a - a| ≤ δ) :
    |calibratedEvidenceVariance M H X - limitCov M tests H .evidence H .evidence| ≤
      calibrationVarianceConstant M H * δ := by
  let a := fun s => fittedMass M X (r s)
  have ha : Measurable a := measurable_fittedMass M measurable_const (by unfold r; fun_prop)
  have hr (s : ℝ) (hs : 0 ≤ s) : r s ∈ Icc 0 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  have hcut (s : ℝ) (hs : 0 ≤ s) : a s ∈ Icc 0 1 ∧ |a s - r s| ≤ δ :=
    ⟨fittedMass_mem_Icc M X _, hfit _ (hr s hs)⟩
  have hF : Measurable (Function.uncurry (fun s => curveEvidenceResponse M a s H)) :=
    measurable_curveEvidenceResponse_param M (a := fun _ => a)
      (ha.comp measurable_snd) measurable_fst measurable_const measurable_snd
  let C := H * ((2 + 2 * (M.T : ℝ)) + H * (1 + 2 * M.T))
  refine (fittedEvidenceVarianceTarget_sub_bound M tests hH le_rfl
    (ε := C * δ) (by unfold C; positivity) hδ ha
    (fun s hs => ⟨hpos _ (Real.exp_pos _), (hcut s hs.1.le).1.2⟩)
    (fun s hs => (hcut s hs.1.le).2) hF ?_ ?_).trans ?_
  · intro s hs x
    exact abs_curveEvidenceResponse_le M hs.1 hs.2 x
  · intro s hs
    exact integral_abs_curveEvidenceResponse_sub_le M ha hs.1 hs.2 hδ
      (fun u hu => hcut u (hs.1.trans hu.1))
  · unfold calibrationVarianceConstant C
    apply le_of_eq
    ring

/-- Scalar C1 (34), (61) under the full iid calibration law. -/
theorem calibratedEvidenceVariance_rate (M : Model d) (tests : Tests M k l)
    {H : ℝ} (hH : 0 ≤ H) (hm : 0 < m) :
    (Measure.pi fun _ : Fin m => M.prior).real
      {X | 2 * calibrationVarianceConstant M H / Real.sqrt (Real.sqrt m) <
        |calibratedEvidenceVariance M H X - limitCov M tests H .evidence H .evidence|} ≤
      1 / Real.sqrt (Real.sqrt m) := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (EvidenceCalibration.fittedMass_rate M hm)
  filter_upwards [ae_fittedMass_pos M hm] with X hpos
  intro h
  by_contra hc
  have hb := calibratedEvidenceVariance_sub_bound M tests hH
    (δ := 2 / Real.sqrt (Real.sqrt m)) (by positivity) X hpos
    (fun a ha => le_of_not_gt fun he => hc ⟨a,ha,he⟩)
  rw [← mul_div_assoc, mul_comm _ (2 : ℝ)] at hb
  exact hb.not_gt h

/-- The noiseless fitted scalar target converges to the challenge evidence
diagonal. The calibration size alone tends to infinity. -/
theorem calibratedEvidenceVariance_consistent (M : Model d) (tests : Tests M k l)
    {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    Tendsto (fun m : ℕ => (Measure.pi fun _ : Fin m => M.prior)
      {X | ε ≤ |calibratedEvidenceVariance M H X - limitCov M tests H .evidence H .evidence|})
      atTop (𝓝 0) := by
  have hs : Tendsto (fun m : ℕ => Real.sqrt (Real.sqrt m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim := ENNReal.tendsto_ofReal (Tendsto.const_div_atTop hs (1 : ℝ))
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, (Tendsto.const_div_atTop hs
    (2 * calibrationVarianceConstant M H)).eventually (gt_mem_nhds hε)] with m hm he
  rw [← ofReal_measureReal (μ := Measure.pi fun _ : Fin m => M.prior)]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono ?_).trans (calibratedEvidenceVariance_rate M tests hH hm)
  intro X h
  exact lt_of_lt_of_le he h

/-- Additional row randomness is allowed whenever the calibration projection
still has the iid prior law. -/
theorem calibratedEvidenceVariance_consistent_rows (M : Model d) (tests : Tests M k l)
    {H : ℝ} (hH : 0 ≤ H) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} {size : ℕ → ℕ} (hsize : Tendsto size atTop atTop)
    (X : (n : ℕ) → Ω n → Fin (size n) → Point d)
    (hX : ∀ n, MeasurePreserving (X n) (μ n) (Measure.pi fun _ => M.prior))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ |calibratedEvidenceVariance M H (X n ω) -
      limitCov M tests H .evidence H .evidence|}) atTop (𝓝 0) := by
  refine ((calibratedEvidenceVariance_consistent M tests hH hε).comp hsize).congr (fun n => ?_)
  exact ((hX n).measure_preimage (measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_calibratedEvidenceVariance M H).sub_const
      (limitCov M tests H .evidence H .evidence)))).nullMeasurableSet).symm

/-- C1 (24) on row n with N = n + 2 labels. -/
def evidenceCalibrationSize (H : ℝ) (n : ℕ) : ℕ :=
  max (n+2) ⌈4 * Real.exp H⌉₊

theorem tendsto_evidenceCalibrationSize (H : ℝ) :
    Tendsto (evidenceCalibrationSize H) atTop atTop :=
  tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (le_max_left _ _)) tendsto_id

/-- The noiseless C1 target converges on the original run times an independent
calibration sample with the prescribed schedule. -/
theorem calibratedEvidenceVariance_consistent_run (M : Model d) (tests : Tests M k l)
    {H : ℝ} (hH : 0 ≤ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((runLaw M.toSamplerData n).prod
      (Measure.pi fun _ : Fin (evidenceCalibrationSize H n) => M.prior))
      {ω | ε ≤ |calibratedEvidenceVariance M H ω.2 - limitCov M tests H .evidence H .evidence|})
      atTop (𝓝 0) :=
  calibratedEvidenceVariance_consistent_rows M tests hH (tendsto_evidenceCalibrationSize H)
    (fun _ => Prod.snd) (fun _ => measurePreserving_snd) ε hε

end NestedSampling
