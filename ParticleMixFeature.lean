module

public import ParticleMixTracking
public import ParticleMixStatistic
public import ParticleMenuNativeSpread

/-! # A common clock for a continuously fitted mixture

At the completed index of time s, the next death removes just the first
worst label in the new order. Both rows retain the same other labels,
including any ties. Thus each physical survivor mean has the strict cut
mean as its limit, even before establishing any convergence of the weights.
A continuous function of finitely many means then tracks its own clock. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K) {f : Fin r → E → ℝ} {g : (Fin r → ℝ) → Mix.Weight}

include D in
/-- The clock is continuous for bounded Borel features. -/
theorem continuous_value (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ y, |f i y| ≤ B) (hg : Continuous g) :
    Continuous (Mix.value π z f g) := by
  refine hg.comp (continuous_pi fun i => ?_)
  obtain ⟨B,hB⟩ := bf i
  change Continuous (cutMean π z (f i))
  rw [← funext (D.fluidLiveMean_eq_cutMean D.measurable_rank (hf i))]
  exact continuous_fluidLiveMean_borel M ((hf i).comp D.measurable_encode)
    (fun x => hB (D.encode x))

variable [MeasurableEq E]

/-- The LLN for physical survivor means holds for any predictable mixture,
including the initial deletion and weights identically zero or one. -/
theorem mix_physicalMean_lln (C : Selector E Mix.Weight) {s : ℝ} (hs : 0 ≤ s)
    (hz : Measurable z) {u : E → ℝ} (hu : Measurable u) {B : ℝ} (bu : ∀ y, |u y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |physicalMean z u (D.mixed.targetLive C n ζ (completed n s))
        (ζ.2 (completed n s)).1 - cutMean π z u s|}) atTop (𝓝 0) := by
  obtain ⟨U,hU⟩ := D.mix_inputs C s
  have h := survivor_lln_closed (D.mixed.rule C) D.mixFamily U hU
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) (hu.comp D.mixed.measurable_encode)
    (fun x => bu (D.mixed.encode x)) ε hε
  rw [D.mixed.fluidLiveMean_eq_cutMean hz hu] at h
  refine D.mixed.transfer_prob C ?_ ?_ h
  · intro n
    let k := completed n s
    have hm : Measurable (fun ζ : TargetNoise M E n =>
        physicalMean z u (D.mixed.targetLive C n ζ k) (ζ.2 k).1) :=
      (measurable_physicalMean hz hu n).comp ((D.mixed.measurable_targetLive C n k).prodMk
        ((measurable_pi_apply k).comp measurable_snd).fst)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub_const _))
  · intro n ω ha
    let k := completed n s
    change ε ≤ |physicalMean z u (D.mixed.targetLive C n (D.mixed.inputs n ω) k)
      (ω.2 k).1 - cutMean π z u s| ↔ _
    rw [physicalMean,ha.victim k,ha.live k]
    rfl

/-- The same fit works at every fixed nonnegative time. No exceptional
value of the limiting feature vector has to be excluded. -/
theorem fit_weight_lln (hz : Measurable z) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ y, |f i y| ≤ B) (hg : Continuous g)
    {s : ℝ} (hs : 0 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    let C := Mix.fit z hz f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ | ε ≤
      |(C.c n (completed n s) (D.mixed.targetLive C n ζ (completed n s))
        (ζ.2 (completed n s)).1 : ℝ) - (Mix.value π z f g s : ℝ)|}) atTop (𝓝 0) := by
  intro C
  refine Mix.vector_lln (targetLaw M π)
    (fun n ζ i => physicalMean z (f i) (D.mixed.targetLive C n ζ (completed n s))
      (ζ.2 (completed n s)).1) (fun i => cutMean π z (f i) s) g hg ?_ ε hε
  intro i
  obtain ⟨B,hB⟩ := bf i
  exact D.mix_physicalMean_lln C hs hz (hf i) hB

theorem fit_tracksWeight (hz : Measurable z) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ y, |f i y| ≤ B) (hg : Continuous g) :
    D.TracksWeight (Mix.fit z hz f hf g hg) (Mix.value π z f g) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact D.fit_weight_lln hz hf bf hg (le_of_lt hs)

end ParticleReview.Menu.Lift
