module

public import ParticleGrowingClock

/-! # Widths bounded on the root-population scale

No limit of K / √N is required. The bound implies that batch fractions
converge to zero, as required by the child martingale limit. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing.Wide

def RootBound (K : ∀ n, Width n) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, (width (K n) : ℝ) / Real.sqrt (population n) ≤ C

theorem RootBound.of_tendsto {K : ∀ n, Width n} {c : ℝ}
    (h : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 c)) :
    RootBound K :=
  ⟨c+1, h.eventually_le_const (by linarith)⟩

theorem RootBound.fraction_tendsto {K : ∀ n, Width n} (hw : RootBound K) :
    Tendsto (fun n => fraction (K n)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop C)
    (Eventually.of_forall fun n => (fraction_pos _).le) ?_
  filter_upwards [hC] with n hn
  have hu : 0 < Real.sqrt (population n) := by unfold population; positivity
  exact (le_div_iff₀' hu).mpr ((scaled_fraction_eq _).trans_le hn)

end ParticleReview.Growing.Wide
