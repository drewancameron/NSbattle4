module

public import ParticleBandHighBound
public import ParticleLateSmallNoise
import SourceHigherMoments
import SourceChaining

/-! # Initial cloud on the small-cut scale

Apply the source concentration estimate to one test at time zero.
The mesh term is retained even for cuts with expected count below one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ}

theorem initial_bound (M : Model d) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (n : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
        (∀ x, a ≤ M.mass x → f x = 0) →
        Cap (runLaw M.toSamplerData n) (fun ω => sqrt (population n) *
          |gridTotal (.gaussian M) f n ω 0 - ∫ x, f x ∂M.prior|)
          (P * sqrt (a + 1 / population n)) := by
  let H := log 3 + 12
  let K := sourceConcentrationConstant M 0
  have hH : 0 ≤ H := add_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have hK : 0 ≤ K := sourceConcentrationConstant_nonneg M le_rfl
  refine ⟨K*(sqrt H + H),by positivity,?_⟩
  intro n a ha f hf bf hs
  have hsq (x) : f x ^ 2 ≤ rankMark M a x := by
    unfold rankMark cutTest
    split
    · simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2
    · rename_i hx
      simp [hs x (le_of_not_gt hx)]
  have hle : lpNorm f 2 M.prior ≤ sqrt a := by
    rw [Real.le_sqrt (lpNorm_nonneg) ha.1,lpNorm_two_sq_eq_integral_sq _ hf]
    exact (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (Integrable.of_bound (rankMark_measurable M a).aestronglyMeasurable _
        (ae_of_all _ (rankMark_bound M a))) (ae_of_all _ hsq)).trans_eq (integral_rankMark M ha)
  obtain ⟨hi,hb⟩ := interpolatedSource_family_max_lp M n (le_refl (0:ℝ))
    (fun _ : Unit => f) (fun _ => hf) (fun _ => bf) (fun _ => hle) 12 (by decide)
  norm_num only [Nat.cast_ofNat,Fintype.card_unit,Nat.cast_one,mul_one,one_mul] at hi hb
  have hN : 0 < population n := by unfold population; positivity
  have ha' : sqrt a ≤ sqrt (a+1/population n) := Real.sqrt_le_sqrt
    (le_add_of_nonneg_right (by positivity))
  have hR : 1 / sqrt (population n) ≤ sqrt (a+1/population n) := by
    rw [← Real.sqrt_one,← Real.sqrt_div zero_le_one,Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact le_add_of_nonneg_left ha.1
  refine ((Cap.of_norm hi hb).weaken ?_).upper ?_
  · change K * (sqrt a * sqrt H + H / sqrt (population n)) ≤ _
    rw [mul_assoc,add_mul,mul_comm (sqrt H),div_eq_mul_one_div H]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha' (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hR hH)) hK
  intro ω
  refine le_trans ?_ (le_abs_self _)
  apply le_trans _ (Finset.le_sup'_of_le _ (Finset.mem_univ ()) (le_refl _))
  have h := abs_interpolatedSource_le_supError M.toSamplerData n f ω
    (⟨0,le_rfl,le_rfl⟩ : ClockInterval 0)
  simpa [interpolatedSource,birthNoiseAt,birthNoiseSum,completed,abs_mul,
    abs_of_nonneg (sqrt_nonneg _)] using h

end ParticleReview.Shrinking.High
