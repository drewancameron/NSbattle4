module

public import DriftCoordinateMoment
public import InitialMomentBounds
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # The initial value and integrated physical drift in G3.48 -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace NestedSampling
variable {d : ℕ}

private theorem driftPath_eq (M : Model d) (n : ℕ) {H : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
    centeredRecord M n ω t f - Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f t ω =
      Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior) +
      ∫ s in 0..(t : ℝ), recordPredictiveDrift M H n ω s f := by
  rw [centeredRecord_eq_initial_add_noise_add_drift M t.2 n ω hf hb]
  ring

theorem driftPath_lipschitz (M : Model d) (n : ℕ) {H : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) {R : ℝ≥0}
    (hR : supError H (fun ω s => recordPredictiveDrift M H n ω s f) ω ≤ R) :
    LipschitzWith R (fun t : ClockInterval H =>
      centeredRecord M n ω t f - Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f t ω) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [driftPath_eq M n hf hb ω u, driftPath_eq M n hf hb ω v,
    dist_add_left, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_recordPredictiveDrift M n ω u.2 hf hb)
      (intervalIntegrable_recordPredictiveDrift M n ω v.2 hf hb)]
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  exact (le_sup_recordPredictiveDrift M n ω
    (uIcc_subset_Icc v.2 u.2 (uIoc_subset_uIcc hs)) hf hb).trans hR

/-- G3.36 with the interpolated innovation removed. This includes the initialization. -/
def driftPath (M : Model d) (n : ℕ) {H : ℝ} (_hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => centeredRecord M n ω t f - Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f t ω,
    (driftPath_lipschitz M n (H := H) hf hb ω (Real.le_coe_toNNReal _)).continuous⟩

theorem measurable_driftPath (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (driftPath M n hH hf hb) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let D := M.toSamplerData
  have hm (k : ℕ) : Measurable (birthInnovation D n k f) :=
    (measurable_birthInnovation_completed D n k f hf ⟨B,hb⟩).mono
      ((completedFiltration D n).le _) le_rfl
  have hs : Measurable (birthNoiseSum D n f (completed n t)) :=
    Finset.measurable_sum _ (fun k _ => hm k)
  have hX : Measurable fun ω => centeredRecord M n ω t f :=
    measurable_centeredRecord_param M n measurable_id measurable_const
      (f := fun _ => f) (hf.comp measurable_snd)
  have hW : Measurable (birthNoiseAt D n f t) :=
    (hs.add ((hm (completed n t)).const_mul (population n * t - completed n t))).div_const (population n)
  exact hX.sub (hW.const_mul (Real.sqrt (population n)))

/-- Arzelà–Ascoli in the uniform topology, with a bound at the left endpoint. -/
private theorem compact_drift_family {H : ℝ} (hH : 0 ≤ H) (R : ℝ≥0) :
    ∃ K : Set C(ClockInterval H, ℝ), IsCompact K ∧ ∀ g : C(ClockInterval H, ℝ),
      LipschitzWith R g → |g ⟨0,le_rfl,hH⟩| ≤ R → g ∈ K := by
  let T := ClockInterval H
  let z : T := ⟨0,le_rfl,hH⟩
  let e := ContinuousMap.isometryEquivBoundedOfCompact T ℝ
  let A := {g : BoundedContinuousFunction T ℝ | LipschitzWith R g ∧ |g z| ≤ R}
  let B := (R : ℝ)*H + R
  have hc : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc
    · intro g t hg
      have h := hg.1.dist_le_mul t z
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
        show (z : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg t.2.1] at h
      apply abs_le.mp
      have ha := abs_sub_abs_le_abs_sub (g t) (g z)
      have hb := h.trans (mul_le_mul_of_nonneg_left t.2.2 R.coe_nonneg)
      dsimp only [B]
      linarith [hg.2]
    · exact (LipschitzWith.uniformEquicontinuous _ R (fun g : A => g.2.1)).equicontinuous
  refine ⟨e.symm '' closure A,hc.image e.symm.continuous,fun g hl hz => ?_⟩
  exact ⟨e g,subset_closure (show e g ∈ A from ⟨hl,hz⟩),e.symm_apply_apply g⟩

/-- G3.48, the summand left after subtracting interpolated innovations. The same
compact set works for every row of the physical sampler at a fixed bounded Borel test. -/
theorem isTightMeasureSet_driftPath (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n =>
      (runLaw M.toSamplerData n).map (driftPath M n hH hf hb)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hd := ENNReal.ofReal_pos.mp hδ
  obtain ⟨A,hA⟩ := initial_liveMean_moment_bound M.toSamplerData hf (fun x => abs_le.mp (hb x)) 2
  let D := driftCoordinateMomentBound M H * B
  obtain ⟨r,hr⟩ := exists_gt (max 1 ((A+D^2)/δ))
  have hr1 := (le_max_left _ _).trans_lt hr
  have hr0 : 0 < r := by linarith
  have hrB := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hr)
  let R : ℝ≥0 := ⟨r,hr0.le⟩
  obtain ⟨K,hK,hin⟩ := compact_drift_family hH R
  refine ⟨K,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  let μ := runLaw M.toSamplerData n
  let I := fun ω => Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior)
  let X := supError H (fun ω s => recordPredictiveDrift M H n ω s f)
  let Y := fun ω => |I ω| ^ 2 + (X ω)^2
  obtain ⟨hi,hiB⟩ := hA n
  obtain ⟨hx,hxB⟩ := recordPredictiveDrift_sup_moment M n hH hf hb
  have hY : Integrable Y μ := hi.add hx.integrable_sq
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => add_nonneg (sq_nonneg |I ω|) (sq_nonneg (X ω)))) hY r
  have hbound : μ.real {ω | r ≤ Y ω} ≤ δ := by
    apply le_of_mul_le_mul_left _ hr0
    apply hmark.trans
    change (∫ ω, |I ω|^2 + X ω^2 ∂μ) ≤ r * δ
    rw [integral_add hi hx.integrable_sq, ← lpNorm_two_sq_eq_integral_sq μ
      (measurable_sup_recordPredictiveDrift M n hf hb)]
    exact (add_le_add hiB (pow_le_pow_left₀ lpNorm_nonneg hxB 2)).trans hrB.le
  rw [Measure.map_apply (measurable_driftPath M n hH hf hb) hK.isClosed.measurableSet.compl]
  have htail : μ {ω | r ≤ Y ω} ≤ ε := by
    rw [← ofReal_measureReal]
    exact (ENNReal.ofReal_le_ofReal hbound).trans hδε.le
  refine (measure_mono ?_).trans htail
  intro ω hω
  by_contra! h
  change ¬ r ≤ |I ω|^2 + X ω^2 at h
  have hi' : |I ω| ≤ r := by nlinarith [sq_nonneg (X ω)]
  have hx' : X ω ≤ r := by nlinarith [sq_nonneg |I ω|]
  apply hω
  apply hin _ (driftPath_lipschitz M n (H := H) hf hb ω (R := R) hx')
  change |centeredRecord M n ω 0 f - Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f 0 ω| ≤ r
  have he := driftPath_eq M n hf hb ω (⟨0,le_rfl,hH⟩ : ClockInterval H)
  simp only [intervalIntegral.integral_same,add_zero] at he
  rw [he]
  exact hi'

end NestedSampling
