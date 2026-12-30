module

public import ParticleIntrinsicClock
public import ParticleIntrinsicRank
public import ParticleIntrinsicWalk

/-! # One fitted physical sampler for each orientation

The attempted kernel redraws the radial variable every time. The survivor
fit determines how often to redraw the entire state instead of holding
the second coordinate. The two orientations use different ranks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    {π : Measure E} {z L : E → ℝ}
    {d m : ℕ} {M : Model d} {K : Bool → Fin M.T → Kernel E E}
    {a δ : ℝ}

/-- An atomless uniform score and its complementary upper rank. -/
structure Chart (π : Measure E) (z L : E → ℝ) : Prop where
  measurable : Measurable z
  law : π.map z = unitDraw
  range : ∀ x, z x ∈ Icc (0:ℝ) 1
  score : ∀ x, L x = 1 - z x
  mean : (∫ x, L x ∂π) = 1/2

variable (ν : Measure Y) [IsProbabilityMeasure ν]

theorem increasing : Chart (prior ν) down up :=
  ⟨measurable_down,down_map ν,fun x => Ioc_subset_Icc_self (down_mem x),fun _ => rfl,up_mean ν⟩

theorem decreasing : Chart (prior ν) up down :=
  ⟨measurable_up,up_map ν,fun x => Ico_subset_Icc_self (up_mem x),
    fun _ => (sub_sub_cancel _ _).symm,down_mean ν⟩

namespace Chart
variable (h : Chart π z L)
include h

theorem measurable_score : Measurable L := by rw [funext h.score]; exact measurable_const.sub h.measurable

theorem nonneg (x : E) : 0 ≤ L x := by rw [h.score]; exact sub_nonneg.mpr (h.range x).2

theorem bound (x : E) : |L x| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg x),h.score]; exact sub_le_self _ (h.range x).1

theorem positive : 0 < ∫ x, L x ∂π := by rw [h.mean]; norm_num

def fitted (h : Chart π z L) := fit z h.measurable

variable [IsProbabilityMeasure π] [MeasurableEq E]

theorem compare (D : Lift M π z K) :
    D.MixComparison L h.fitted (reference π z) := by
  have hs : ∀ᵐ y ∂π, 0 < L y ↔ z y < 1 :=
    ae_of_all _ fun y => by rw [h.score]; exact sub_pos
  have hh : D.MixInference L := D.mixInference h.measurable_score h.nonneg h.bound zero_lt_one le_rfl hs
  exact hh.compare (f := fun _ : Fin 1 => z) (fun _ => h.measurable)
    (fun _ => ⟨1, fun x => by rw [abs_of_nonneg (h.range x).1]; exact (h.range x).2⟩)
    continuous_clip

theorem at_mass (D : Lift M π z K) (ha : a ∈ Ioo (0:ℝ) 1) :
    D.MixStopped L (reference π z) (tolerance a) (-Real.log a) := by
  obtain ⟨_,stop⟩ := (h.compare D).stopped (tolerance_pos ha)
  exact stop.at_crossing (neg_nonneg.mpr (Real.log_neg ha.1 ha.2).le)
    (crossing h.measurable h.law h.range h.score h.mean ha)

/-- The fitted decision for the next event after the actual strict hit. -/
theorem next (D : Lift M π z K) (ha : a ∈ Ioo (0:ℝ) 1) (ε : ℝ) (he : 0 < ε) :
    let C := h.fitted
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |(D.nextWeight C n ζ (D.mixed.targetIndex C L (tolerance a) n ζ) : ℝ) - a/2|})
        atTop (𝓝 0) := by
  have hi : Integrable z π := .of_bound h.measurable.aestronglyMeasurable 1 (ae_of_all _ fun x =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (h.range x).1]; exact (h.range x).2)
  have href := reference_eq h.measurable h.law (neg_nonneg.mpr (Real.log_neg ha.1 ha.2).le)
  rw [r,neg_neg,Real.exp_log ha.1] at href
  rw [← href]
  exact D.fit_weight_stopped (f := fun _ : Fin 1 => z) (fun _ => h.measurable)
    (fun _ => hi) continuous_clip (h.at_mass D ha) ε he

end Chart

/-- A common base lift for all selectors, tolerances and marks. -/
abbrev Run (z : ℝ × Y → ℝ) {m : ℕ} (hm : 0 < m) :=
  Lift (Plateau.witness m hm) (prior ν) z (branches radial ν m)

variable [StandardBorelSpace Y]

theorem sampler {z L : ℝ × Y → ℝ} (h : Chart (prior ν) z L) (hm : 0 < m) :
    ∃ D : Run ν z hm, D.MixComparison L h.fitted (reference (prior ν) z) ∧
      ∀ {a : ℝ}, a ∈ Ioo (0:ℝ) 1 →
        D.MixStopped L (reference (prior ν) z) (tolerance a) (-Real.log a) := by
  obtain ⟨D⟩ := Menu.exists_lift _ (Conull.plane_uniform hm) (prior ν) z h.measurable h.law
    (branches radial ν m) (branches_markov radial ν m) (branches_reversible radial ν m)
  exact ⟨D,h.compare D, fun {_} => h.at_mass D⟩

end ParticleReview.Intrinsic
