module

public import ParticleTimeTrapDefs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases

/-! # Two rectangular regions of large prior density

A box at abscissa s has width exp(-s²). Using s+1 in the Gaussian
factor makes the transverse width small enough across the box.
The height varies by at most a factor e on this interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking

def trapWidth (s : ℝ) : ℝ := exp (-(s^2))

def trapThin (s : ℝ) : ℝ := exp (-((s+1)^2 + (s-1/2)^4 + 1))

def trapBox (s : ℝ) : Set (Point 2) :=
  {x | x 0 ∈ Icc s (s + trapWidth s) ∧ x 1 ∈ Icc 0 (trapThin s)}

theorem measurableSet_trapBox (s : ℝ) : MeasurableSet (trapBox s) := by
  have h (i : Fin 2) : Measurable (fun x : Point 2 => x i) :=
    (EuclideanSpace.proj i : Point 2 →L[ℝ] ℝ).measurable
  exact (measurableSet_Icc.preimage (h 0)).inter (measurableSet_Icc.preimage (h 1))

theorem volume_trapBox (s : ℝ) :
    volume (trapBox s) = ENNReal.ofReal (trapWidth s * trapThin s) := by
  let I : Fin 2 → Set ℝ := ![Icc s (s + trapWidth s), Icc 0 (trapThin s)]
  have hm : MeasurableSet (Set.pi univ I) := MeasurableSet.univ_pi (by
    intro i; fin_cases i <;> exact measurableSet_Icc)
  have he : trapBox s = WithLp.ofLp ⁻¹' Set.pi univ I := by
    ext x
    simp only [trapBox, mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ, forall_const]
    exact ⟨fun h i => by fin_cases i; exact h.1; exact h.2,fun h => ⟨h 0,h 1⟩⟩
  rw [he, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp [I,Real.volume_Icc,ENNReal.ofReal_mul (show 0 ≤ trapWidth s from (exp_pos _).le)]

theorem trapWidth_small {s : ℝ} (hs : 16 ≤ s) : trapWidth s ≤ 1/4 := by
  rw [trapWidth, exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by nlinarith [add_one_le_exp (s^2)])

theorem trapThin_small (s : ℝ) : trapThin s ≤ 1 := by
  rw [trapThin, exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

private theorem trapHeight_change {s u : ℝ} (hs : 16 ≤ s)
    (hu : u ∈ Icc s (s + trapWidth s)) :
    (u-1/2)^4 ≤ (s-1/2)^4 + 1 := by
  have h : 4*s^3 ≤ exp (s^2) := by
    have hs' : 0 < s := by linarith
    have he := add_one_le_exp (s^2/2)
    have he' := pow_le_pow_left₀ (by positivity) he 2
    rw [sq (exp _),← exp_add,add_halves] at he'
    linarith only [he', mul_le_mul_of_nonneg_right hs (pow_nonneg hs'.le 3),
      sq_nonneg s]
  have h' : 4*s^3 * (u-s) ≤ 1 := by
    have ha : u-s ≤ trapWidth s := by linarith only [hu.2]
    have hb := mul_le_mul h ha (sub_nonneg.mpr hu.1) (exp_pos _).le
    rwa [trapWidth,← exp_add,add_neg_cancel,exp_zero] at hb
  have hu' : u - 1/2 ≤ s := by linarith only [hu.2,trapWidth_small hs]
  have h₁ : 0 ≤ s - 1/2 := by linarith
  have h₂ : 0 ≤ u - 1/2 := by linarith [hu.1]
  have h₃ : s - 1/2 ≤ s := by linarith
  have hb := mul_le_mul (add_le_add hu' h₃) (add_le_add
    (pow_le_pow_left₀ h₂ hu' 2) (pow_le_pow_left₀ h₁ h₃ 2)) (by positivity) (by linarith)
  linarith only [h',mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu.1)]

theorem trapDensity_box {s : ℝ} (hs : 16 ≤ s) {x : Point 2} (hx : x ∈ trapBox s) :
    exp (-1) * trapHeight s ≤ trapDensity x ∧ trapDensity x ≤ exp 1 * trapHeight s := by
  have hp : 0 ≤ s - 1/2 := by linarith
  have hu := trapHeight_change hs hx.1
  have he : exp ((x 0)^2) * trapHeight (x 0) * x 1 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hx.2.2 (mul_pos (exp_pos _) (trapHeight_pos _)).le).trans ?_
    rw [trapThin,trapHeight,← exp_add,← exp_add,exp_le_one_iff]
    linarith only [hu,pow_le_pow_left₀ (by linarith [hx.1.1] : 0 ≤ x 0)
      (show x 0 ≤ s+1 by linarith [hx.1.2,trapWidth_small hs]) 2]
  have hl := mul_nonneg (mul_pos (exp_pos ((x 0)^2)) (trapHeight_pos (x 0))).le hx.2.1
  unfold trapDensity
  rw [mul_comm (trapHeight (x 0))]
  constructor
  · apply mul_le_mul _ _ (trapHeight_pos _).le (exp_pos _).le
    · exact exp_le_exp.mpr (by linarith only [pow_le_pow_left₀ hl he 2])
    · exact exp_le_exp.mpr (pow_le_pow_left₀ hp
        (show s-1/2 ≤ x 0-1/2 by linarith [hx.1.1]) 4)
  · refine (mul_le_of_le_one_left (trapHeight_pos _).le (exp_le_one_iff.mpr
      (neg_nonpos.mpr (sq_nonneg _)))).trans ?_
    rw [trapHeight,trapHeight,← exp_add,exp_le_exp]
    linarith only [hu]

end ParticleReview.Shrinking
