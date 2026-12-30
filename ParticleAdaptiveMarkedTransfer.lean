module

public import ParticleAdaptiveMarkedTrim
public import ParticleRawLiveTransfer
import all ParticleRawAgreement

/-! # Time-integrated Borel live comparison on the two raw rows

Use the clipped reference only up to the last required birth. On the
activation event, the unit cut controls the live residual pathwise, so
its fourth moment suffices without a rate for the activation probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

namespace AdaptiveRule

theorem measurable_integral_abs_liveResidual (S : AdaptiveRule M) (n : ℕ) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => ∫ s in Ioc 0 H, |S.liveResidual n f ω s|) :=
  ((S.measurable_liveResidual n hf).norm.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc (0:ℝ) H))).measurable

private theorem abs_liveResidual_le_physical (S : AdaptiveRule M)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    let F : Fin 1 → PhysicalTest d := fun _ => .recordCut (.unitCut d)
    |S.liveResidual n f ω t| ≤ 2*B * (‖S.physicalValue F n ω t‖ + 1) := by
  intro F
  have hB := (abs_nonneg _).trans (hb 0)
  have hu : |S.unitCutValue n ω t| ≤ ‖S.physicalValue F n ω t‖ :=
    norm_le_pi_norm (S.physicalValue F n ω t) 0
  have hN : 1 ≤ sqrt (population n) :=
    one_le_sqrt.mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [liveResidual,← sub_add]
  apply (abs_add_le ..).trans
  apply (add_le_add (S.live_sub_centeredRecord_le n ω ht hb) (abs_mul _ _).le).trans
  have hτ := mul_le_mul_of_nonneg_right (abs_liveTraceCoeff_le M hb t)
    (abs_nonneg (S.unitCutValue n ω t))
  linarith [mul_le_mul_of_nonneg_left hu hB, div_le_self (by positivity : 0 ≤ 2*B) hN]

end AdaptiveRule

/-- G4.56 on the raw fitted and raw oracle rules. The absolute integral
controls all terminal times in the closed horizon for this fixed mark. -/
theorem raw_integrated_liveResidual_rowL2 (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    RowL2 M (fun n ω => ∫ s in Ioc 0 H, |A.liveResidual n f ω s|) := by
  obtain ⟨c,C,band⟩ := rawBand_exists M hκ H
  obtain ⟨S,hS,agree⟩ := band.reference hH hA
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ band.pos band.lt.le hS hH
  have ref := S.integrated_liveResidual_rowL2 _ E hsel hH hf hb
  let F : Fin 1 → PhysicalTest d := fun _ => .recordCut (.unitCut d)
  let X := fun n ω => pathSup H (A.physicalValue F n ω)
  let D := clipActivation M c C κ H
  let Y := fun n => X n + (fun _ => (1:ℝ))
  let Z := fun n => (D n).indicator (Y n)
  have hD : ∀ n, MeasurableSet (D n) := measurableSet_clipActivation M c C κ H
  have hY (n) : Measurable (Y n) := (A.measurable_physical_pathSup F hH n).add measurable_const
  obtain ⟨U,hU⟩ := (raw_moments_both M hκ hH hA).physical F (2*2) (by decide)
  have hy (n) : MemLp (Y n) (↑(2*2:ℕ)) (runLaw M.toSamplerData n) ∧
      lpNorm (Y n) (↑(2*2:ℕ)) (runLaw M.toSamplerData n) ≤ U + 1 := by
    refine ⟨(hU n).1.add (memLp_const _), (lpNorm_add_le (hU n).1 (by norm_num)).trans ?_⟩
    exact add_le_add (hU n).2.1 (by simp)
  have hz : RowL2 M Z := by
    have h := RawBand.gap_of_agreement (M := M) (X := Y) (Y := Y) (Z := Z)
      (by decide : 0 < 2) (fun n => (hY n).indicator (hD n)) hD (band.activation_tendsto hH)
      (fun n ω h => indicator_of_notMem h _) (fun n ω => by
        by_cases h : ω ∈ D n <;> simp [Z,h]) hy hy
    simpa only [RowL2, Nat.cast_ofNat] using h
  refine (ref.add (hz.const_mul (2*B*H))).of_dom
    (fun n => (A.measurable_integral_abs_liveResidual n H hf).aestronglyMeasurable) ?_
  intro n ω
  by_cases h : ω ∈ D n
  · rw [show Z n ω = Y n ω from indicator_of_mem h _]
    apply le_add_of_nonneg_of_le (integral_nonneg fun _ => abs_nonneg _)
    have hB := (abs_nonneg _).trans (hb 0)
    have hd (t : ClockInterval H) : |A.liveResidual n f ω t| ≤ 2*B * Y n ω :=
      (A.abs_liveResidual_le_physical hb n ω t.2.1).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (le_ciSup ((A.finiteJumpExpansion_physical F hH n).bounded ω) t) 1)
        (by positivity))
    have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 H)
      (f := fun s => |A.liveResidual n f ω s|) (C := 2*B * Y n ω) measure_Ioc_lt_top
      (fun s hs => (abs_abs _).trans_le (hd ⟨s,Ioc_subset_Icc_self hs⟩))
    rw [Real.volume_real_Ioc, sub_zero, max_eq_left hH] at hbound
    exact hbound.trans_eq (by ring)
  · have he := agree n ω h
    rw [show Z n ω = 0 from indicator_of_notMem h _, mul_zero,add_zero,
      abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have hk : completed n t ≤ completed n H :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity))
    have ht' := Ioc_subset_Icc_self ht
    simp only [AdaptiveRule.liveResidual,AdaptiveRule.liveMean,he.live _ (Nat.le_succ_of_le hk),
      AdaptiveRule.centeredRecord,he.recordAt t ht',he.unitCutValue t ht']

end ParticleReview
