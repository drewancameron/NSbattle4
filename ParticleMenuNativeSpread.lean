module

public import ParticleMenuFeature
public import ParticleMenuNative

/-! # Native spread of a feature on a strict target cut

Both moments are integrals against the target prior. Equality of ranks
almost surely suffices because the fluid cut is deterministic. In
particular the spread used for a switching threshold is independent of
the auxiliary encoding. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory
namespace ParticleReview.Menu
variable {E : Type*} [MeasurableSpace E]

/-- Mean of a target feature on the strict rank cut at physical time s. -/
def cutMean (π : Measure E) (z f : E → ℝ) (s : ℝ) : ℝ :=
  (∫ y in {y | z y < r s}, f y ∂π) / r s

/-- The variance on the strict cut, computed entirely on the target. -/
def spreadAt (π : Measure E) (z f : E → ℝ) (s : ℝ) : ℝ :=
  cutMean π z (fun y => f y ^ 2) s - cutMean π z f s ^ 2

namespace Lift
variable {d : ℕ} {M : Model d} {ι : Type} {π : Measure E} {z f : E → ℝ}
    {K : ι → Fin M.T → Kernel E E} (D : Lift M π z K) {B : ℝ}

theorem fluidLiveMean_eq_cutMean (hz : Measurable z) (hf : Measurable f) (s : ℝ) :
    fluidLiveMean M s (f ∘ D.encode) = cutMean π z f s := by
  have hs : MeasurableSet {y | z y < r s} := measurableSet_lt hz measurable_const
  rw [fluidLiveMean, cutMean, ← integral_indicator hs]
  conv_rhs => rw [← D.map_prior]
  rw [integral_map D.measurable_encode.aemeasurable (hf.indicator hs).aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  filter_upwards [D.rank_encode] with x hx
  simp only [cutTest, Function.comp_apply, Set.indicator, Set.mem_ofPred_eq, hx]

theorem fluidSpread_eq_of_measurable (hz : Measurable z) (hf : Measurable f) (s : ℝ) :
    fluidSpread M (f ∘ D.encode) s = spreadAt π z f s :=
  congrArg₂ (· - ·) (D.fluidLiveMean_eq_cutMean hz (hf.pow_const 2) s)
    (congrArg (· ^ 2) (D.fluidLiveMean_eq_cutMean hz hf s))

/-- A nonempty menu already supplies measurability of its shared rank. -/
theorem fluidSpread_eq [Nonempty ι] (hf : Measurable f) (s : ℝ) :
    fluidSpread M (f ∘ D.encode) s = spreadAt π z f s := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact D.fluidSpread_eq_of_measurable (D.rank_eq i ▸ (D.presentation i).measurable_rank) hf s

include D in
theorem continuous_spreadAt [Nonempty ι] (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    Continuous (spreadAt π z f) := by
  rw [← funext (D.fluidSpread_eq hf)]
  have hm := hf.comp D.measurable_encode
  have hq (x : Point d) : |(f ∘ D.encode) x ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
  exact (continuous_fluidLiveMean_borel M (hm.pow_const 2) hq).sub
    ((continuous_fluidLiveMean_borel M hm (fun x => hb (D.encode x))).pow 2)

end Lift
end ParticleReview.Menu
