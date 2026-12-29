module

public import ParticleAdaptiveOrbitMoment
public import ParticleAdaptiveLocalizedSource
public import ParticleAdaptiveBrackets

/-! # All positive integer source and record moments on adaptive rows

The common grid for the interpolated source includes the last partial cell.
The word supremum is taken only after fixing the leaves. The constants can
then be chosen uniformly over all those deterministic leaf families. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
variable {H : ℝ} (E : S.Envelope H)

include E

/-- G4.18 for every positive integer order and the entire real-parameter mixed-word
class. One constant works for all rows, depths and Borel leaves in the unit envelope. -/
theorem wordOrbitSource_uniform_order [NeZero m]
    (p : ℕ) (hp : 0 < p)
    (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
        MemLp (S.wordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.wordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2 := by
  obtain ⟨R,hR⟩ := sourceRho_bddAbove
  have hR' : 0 ≤ R := (sourceRho_nonneg 0).trans (hR (mem_range_self 0))
  let c := E.localizedConstant p
  let w := W.entropyConstant m
  have hc : 0 ≤ c := E.localizedConstant_nonneg hH p
  have hw : 1 ≤ w := W.one_le_entropyConstant m
  refine ⟨c * (1+R) * w, by positivity, ?_⟩
  intro F hF hb k n
  let v := w*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le hw (one_le_pow₀ (by simp))
  have hv' : 0 ≤ v := zero_le_one.trans hv
  have hsv : sqrt v ≤ v := (Real.sqrt_le_iff).mpr ⟨hv', by nlinarith [mul_nonneg hv' (sub_nonneg.mpr hv)]⟩
  have prop := W.wordOrbitTest_properties hF hb (k := k)
  obtain ⟨hm,hh⟩ := S.localized_source_rate E
    (W.fullWordSourceBrackets F k hF hb) n p hp hH
    (fun i => (prop i).1) (σ := 1) (fun i =>
      (lpNorm_mono_real (memLp_const (1:ℝ)) (prop i).2).trans_eq (by simp))
    le_rfl hv (fun j => W.wordTemplate_log_card m k j (Nat.pos_of_ne_zero (NeZero.ne m)))
    (S.measurable_wordOrbitSource W hF hb k n hH)
  refine ⟨hm, hh.trans ?_⟩
  simp only [sourcePsi, log_one, sub_zero, sqrt_one, mul_one]
  change c*(sqrt v + v*sourceRho n) ≤ _
  calc
    _ ≤ c*(v + v*R) := mul_le_mul_of_nonneg_left
      (add_le_add hsv (mul_le_mul_of_nonneg_left (hR (mem_range_self n)) hv')) hc
    _ = _ := by dsimp [v]; ring

variable (hsel : S.Selects W H)
include hsel

/-- G4.21. Keep the constant one among the leaves to control the current cut. -/
theorem wordOrbitRecord_uniform_order [NeZero m] (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord W F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ C*((k:ℝ)+1)^2 := by
  obtain ⟨_,hB,h⟩ := S.wordOrbitSource_uniform_order W E (m := m) p hp hH
  exact S.wordOrbitRecord_uniform_order_of_source W E hsel p hp hH hB h

/-- G2T.56 for every positive integer moment order and every bounded Borel test. -/
theorem centeredRecord_sup_moment (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {g : Point d → ℝ}, Measurable g → ∀ {C : ℝ},
      (∀ x, |g x| ≤ C) →
      let X := supError H (fun ω t => S.centeredRecord n ω t g)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K*C := by
  obtain ⟨B,hB,h⟩ := S.wordOrbitSource_uniform_order W E (m := 2) p hp hH
  refine ⟨_, ?_, fun n _ hg _ hb => S.centeredRecord_sup_moment_of_source W E hsel p hp hH hB h n hg hb⟩
  unfold wordOrbitDriftCoefficient Envelope.binMomentBound Envelope.constant
  positivity

end ParticleReview.AdaptiveRule
