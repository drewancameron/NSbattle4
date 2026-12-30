module

public import ParticleMixStatistic
public import ParticleMenuExamples

/-! # A continuous variance fit for two unequal peaks

The probability of the longer step is eight times the survivor variance,
clipped to the unit interval. The two moves have lengths 1/2 and 1/16.
At the strict cut at score four, the deterministic limiting weight gives
a one-attempt bridge probability of 41/144 from either peak core. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
namespace Mix
variable {E : Type*} {f : E → ℝ}

/-- Supply the first and second moments in this order. -/
def varianceFeatures (f : E → ℝ) (i : Fin 2) : E → ℝ :=
  if i = 0 then f else fun x => f x ^ 2

theorem bounded_varianceFeatures {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∀ i, ∃ U : ℝ, ∀ x, |varianceFeatures f i x| ≤ U := by
  intro i
  unfold varianceFeatures
  split
  · exact ⟨B,hb⟩
  · refine ⟨B^2,fun x => ?_⟩
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2

/-- Zero variance gives the short walk without division by a fitted scale. -/
def varianceWeight (x : Fin 2 → ℝ) : Weight :=
  projIcc 0 1 zero_le_one (8 * (x 1 - x 0 ^ 2))

theorem continuous_varianceWeight : Continuous varianceWeight := by
  unfold varianceWeight
  exact continuous_projIcc.comp
    (continuous_const.mul ((continuous_apply 1).sub ((continuous_apply 0).pow 2)))

variable [MeasurableSpace E]

theorem measurable_varianceFeatures (hf : Measurable f) :
    ∀ i, Measurable (varianceFeatures f i) := by
  intro i
  unfold varianceFeatures
  split
  · exact hf
  · exact hf.pow_const 2

theorem value_variance (π : Measure E) (z f : E → ℝ) (s : ℝ) :
    (value π z (varianceFeatures f) varianceWeight s : ℝ) =
      max 0 (min 1 (8 * Menu.spreadAt π z f s)) := rfl

/-- The finite row uses every surviving label, including tied survivors. -/
theorem fit_variance (z : E → ℝ) (hz : Measurable z) (hf : Measurable f)
    (n k : ℕ) (X : Label n → E) (o : OrderCode n) :
    ((fit z hz (varianceFeatures f) (measurable_varianceFeatures hf) varianceWeight
      continuous_varianceWeight).c n k X o : ℝ) =
      max 0 (min 1 (8 * Menu.physicalSpread z f X o)) := rfl

end Mix

namespace TwinPeaks
open Menu
variable {m : ℕ}

def mixFit : Selector ℝ Mix.Weight :=
  Mix.fit _ (RandomRank.measurable_scoreRank unitDraw measurable_score)
    (Mix.varianceFeatures feature) (Mix.measurable_varianceFeatures measurable_feature)
    Mix.varianceWeight Mix.continuous_varianceWeight

def mixClock : ℝ → Mix.Weight :=
  Mix.value unitDraw (RandomRank.scoreRank unitDraw score) (Mix.varianceFeatures feature)
    Mix.varianceWeight

theorem mixClock_zero : (mixClock 0 : ℝ) = 2/3 := by
  rw [mixClock,Mix.value_variance,spread_zero]
  norm_num

theorem mixClock_two_peaks : (mixClock (-Real.log (3/4)) : ℝ) = 41/72 := by
  rw [mixClock,Mix.value_variance,spread_two_peaks]
  norm_num

theorem mixClock_log_four : (mixClock (Real.log 4) : ℝ) = 1/24 := by
  rw [mixClock,Mix.value_variance,spread_log_four]
  norm_num

/-- The reference rule visits a full interval of weights up to the
disappearance of the lower peak. No monotonicity of the variance is assumed. -/
theorem mixClock_range {d : ℕ} {M : Model d} {K : Bool → Fin M.T → Kernel ℝ ℝ}
    (D : Lift M unitDraw (RandomRank.scoreRank unitDraw score) K) :
    Icc (1/24:ℝ) (2/3) ⊆ (fun s => (mixClock s : ℝ)) '' Icc 0 (Real.log 4) := by
  have hc : Continuous (fun s => (mixClock s : ℝ)) := by
    simp only [mixClock,Mix.value_variance]
    exact continuous_const.max (continuous_const.min (continuous_const.mul
      (D.continuous_spreadAt measurable_feature abs_feature_le)))
  have h := intermediate_value_Icc' (Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num))
    hc.continuousOn
  simpa only [mixClock_zero,mixClock_log_four] using h

/-- One-attempt probability given a weight fixed before the seed and proposal
draws. The event is contained in the strict score cut and excludes the seed. -/
theorem mix_bridge_weight (p : Mix.Weight) (j : Fin m) {x : ℝ}
    (hx : x ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    Mix.kernel p (fun b => walks m b j) x
      ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x) =
      ENNReal.ofReal (p.val / 2) := by
  let A := {y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x
  have h : intervalWalk (1/2) x A = 2⁻¹ ∧ intervalWalk (1/16) x A = 0 := by
    rcases hx with hx | hx
    · obtain ⟨_,_,ht,_,hf,_⟩ := Bridge.from_high hx
      exact ⟨ht,hf⟩
    · obtain ⟨_,_,ht,_,hf⟩ := Bridge.from_low hx
      exact ⟨ht,hf⟩
  change ENNReal.ofReal p.val * intervalWalk (1/2) x A +
    ENNReal.ofReal (1-p.val) * intervalWalk (1/16) x A = _
  rw [h.1,h.2,mul_zero,add_zero,div_eq_mul_inv,ENNReal.ofReal_mul p.2.1,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- At score four the limiting long-step probability is 41/72. -/
theorem mix_bridge (j : Fin m) {x : ℝ} (hx : x ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8)) :
    Mix.kernel (mixClock (-Real.log (3/4))) (fun b => walks m b j) x
      ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x) =
      ENNReal.ofReal (41/144) := by
  rw [mix_bridge_weight _ _ hx,mixClock_two_peaks]
  congr 1
  norm_num

end TwinPeaks
end ParticleReview
