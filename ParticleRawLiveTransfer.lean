module

public import ParticleRawPhysicalComparison
public import ParticleAdaptiveLiveComparison
public import ParticleRawLiveBound
public import ParticleRawJointDefs

/-! # Transfer of the live comparison to both unclipped rules

The discrepancy uses a bounded coefficient at positive times and zero
at the initial knot. The exceptional event costs only a fourth moment of
the unit cut, even for marks that vary along a likelihood surface.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview
variable {d m l : ℕ} {M : Model d} {κ H : ℝ} {A : AdaptiveRule M}

/-- G5.41. The reference comparison is needed only on the closed horizon. -/
theorem raw_live_of_reference (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    {f : Point d → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (href : ∀ {c C : ℝ}, 0 < c → c ≤ C → ∀ S : AdaptiveRule M,
      S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        UniformRowL2 M H (fun n => S.liveResidual n f)) :
    UniformRowL2 M H (fun n => A.liveResidual n f) := by
  have hB := (abs_nonneg _).trans (hb 0)
  let F : Fin 1 → PhysicalTest d := fun _ => .recordCut (.unitCut d)
  refine raw_uniform_comparison hκ hH hA (fun S n => S.liveResidual n f)
    (fun n => (A.liveResidual_sup n hH hf hb).1) href ?_ F (by positivity : 0 ≤ 2*B) ?_
  · intro S n ω he t
    have hk : completed n t ≤ completed n H :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity))
    simp only [AdaptiveRule.liveResidual,AdaptiveRule.liveMean,he.live _ (Nat.le_succ_of_le hk),
      AdaptiveRule.centeredRecord,he.recordAt t t.2,he.unitCutValue t t.2]
  · intro n ω t
    have hu : |A.unitCutValue n ω t| ≤ ‖A.physicalValue F n ω t‖ :=
      norm_le_pi_norm (A.physicalValue F n ω t) 0
    have hN : 1 ≤ sqrt (population n) :=
      one_le_sqrt.mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [AdaptiveRule.liveResidual,← sub_add]
    apply (abs_add_le ..).trans
    apply (add_le_add (A.live_sub_centeredRecord_le n ω t.2.1 hb) (abs_mul _ _).le).trans
    have hτ := mul_le_mul_of_nonneg_right (abs_liveTraceCoeff_le M hb (t:ℝ))
      (abs_nonneg (A.unitCutValue n ω t))
    linarith [mul_le_mul_of_nonneg_left hu hB, div_le_self (by positivity : 0 ≤ 2*B) hN]

theorem raw_liveComparison (hκ : 0 < κ) (hH : 0 ≤ H)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ)
    {f : Point d → ℝ} (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    UniformRowL2 M H (fun n => A.liveResidual n f) :=
  raw_live_of_reference hκ hH hA hf hb
    (fun hc hC S hS => S.liveComparison κ hc hC hS hH hf hb)

namespace AdaptiveRule
variable (S : AdaptiveRule M) (F : Tests M m l)

theorem scaled_cut (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin l) :
    S.scaled F n ω t (.cut i) = S.centeredRecord n ω t (cutTest M (r t) (F.base i)) := by
  rw [scaled,observe,centre,centeredRecord,fluidRecordMean_cutTest]

theorem scaled_one (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.scaled F n ω t (.cut F.oneIndex) = S.unitCutValue n ω t := by
  rw [S.scaled_cut,F.one_eq]; rfl

theorem corrected_eq (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (i : Fin l) :
    S.corrected F n ω t i = S.centeredRecord n ω t (cutTest M (r t) (F.base i)) -
      liveTraceCoeff M (F.base i) t * S.unitCutValue n ω t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [corrected,liveTraceCoeff,S.scaled_cut]
  · simp only [corrected,ite_eq_right h.ne',liveTraceCoeff,ite_eq_left h,S.scaled_one,S.scaled_cut]

theorem supError_live_eq (H : ℝ) (n : ℕ) (i : Fin l) :
    supError H (fun ω t => S.scaled F n ω t (.live i) - S.corrected F n ω t i) =
      supError H (S.liveResidual n (F.base i)) := by
  funext ω
  apply iSup_congr
  intro t
  dsimp only
  rw [S.corrected_eq F n ω t.2.1]
  rfl

end AdaptiveRule
end ParticleReview
