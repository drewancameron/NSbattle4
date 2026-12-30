module

public import ParticleMixPrior
public import ParticleMixPeaks
import ParticleAdaptiveOracle

/-! # Integrable survivor features and the next weight at a random index

On each finite horizon the survivor law of large numbers holds for every
prior-integrable feature. A consistent random index can therefore replace
a fixed grid index. This concerns the weight the sampler would use for
its next birth after that index. No unbounded report is used in the CLT. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview
namespace Menu.Lift

variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z u L : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K) {f : Fin r → E → ℝ} {g : (Fin r → ℝ) → Mix.Weight}

include D in
theorem continuous_cutMean_integrable (hu : Measurable u) (bu : Integrable u π) :
    Continuous (cutMean π z u) := by
  rw [← funext (D.fluidLiveMean_eq_cutMean D.measurable_rank hu)]
  rw [← D.map_prior] at bu
  exact continuous_fluidLiveMean_integrable M (hu.comp D.measurable_encode)
    (bu.comp_measurable D.measurable_encode)

include D in
theorem continuous_value_integrable (hf : ∀ j, Measurable (f j))
    (bf : ∀ j, Integrable (f j) π) (hg : Continuous g) :
    Continuous (Mix.value π z f g) :=
  hg.comp (continuous_pi fun j => D.continuous_cutMean_integrable (hf j) (bf j))

/-- Weight proposed after k replacements, using the cloud at k and the
fresh order for event k+1. It is well defined even after a strict stop. -/
def nextWeight (C : Selector E Mix.Weight) (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) : Mix.Weight :=
  C.c n k (D.mixed.targetLive C n ζ k) (ζ.2 k).1

variable [MeasurableEq E]

/-- One exceptional event for every death through a fixed horizon. No
moment beyond integrability is required for the survivor feature. -/
theorem mix_physicalMean_uniform (C : Selector E Mix.Weight) {H : ℝ} (hH : 0 ≤ H)
    (hu : Measurable u) (bu : Integrable u π) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ | ∃ k ≤ completed n H,
      ε < |physicalMean z u (D.mixed.targetLive C n ζ k) (ζ.2 k).1 -
        cutMean π z u ((k:ℝ)/population n)|}) atTop (𝓝 0) := by
  obtain ⟨U,hU⟩ := D.mix_inputs C H
  have hi : Integrable (u ∘ D.mixed.encode) M.prior := by
    rw [← D.mixed.map_prior] at bu
    exact bu.comp_measurable D.mixed.measurable_encode
  have ha := (D.mixed.rule C).survivorMean_uniform D.mixFamily U hU hH
    (hu.comp D.mixed.measurable_encode) hi hε
  simp_rw [D.mixed.fluidLiveMean_eq_cutMean D.measurable_rank hu] at ha
  refine D.mixed.transfer_prob C (X := fun n => {ω | ∃ k ≤ completed n H,
    ε < |(D.mixed.rule C).survivorMean n k ω (u ∘ D.mixed.encode) -
      cutMean π z u ((k:ℝ)/population n)|}) ?_ ?_ ?_
  · intro n
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : k ≤ completed n H
    · simp only [hk,true_and]
      have hm : Measurable (fun ζ : TargetNoise M E n =>
          physicalMean z u (D.mixed.targetLive C n ζ k) (ζ.2 k).1) :=
        (measurable_physicalMean D.measurable_rank hu n).comp
          ((D.mixed.measurable_targetLive C n k).prodMk
            ((measurable_pi_apply k).comp measurable_snd).fst)
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm.sub_const _))
    · simp [hk]
  · intro n ω h
    simp only [mem_ofPred_eq]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    change ε < |physicalMean z u (D.mixed.targetLive C n (D.mixed.inputs n ω) k)
      (ω.2 k).1 - cutMean π z u ((k:ℝ)/population n)| ↔ _
    rw [physicalMean,h.victim k,h.live k]
    rfl
  · refine (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top).mp ?_
    rw [ENNReal.toReal_zero]
    exact ha

/-- Random times need only be consistent in outer probability. -/
theorem mix_physicalMean_random (C : Selector E Mix.Weight) (hu : Measurable u)
    (bu : Integrable u π) {s : ℝ} (hs : 0 ≤ s) (J : ∀ n, TargetNoise M E n → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(J n ζ : ℝ)/population n - s|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |physicalMean z u (D.mixed.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1 -
        cutMean π z u s|}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((D.continuous_cutMean_integrable hu bu).continuousAt (x := s)) (ε/2) (half_pos hε)
  have h := (hJ δ hδ).add
    (D.mix_physicalMean_uniform C (add_nonneg hs hδ.le) hu bu (ε/2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ζ hζ
  by_cases ht : δ ≤ |(J n ζ : ℝ)/population n - s|
  · exact Or.inl ht
  have hlt := not_le.mp ht
  have hN : 0 < population n := by unfold population; positivity
  have hk : J n ζ ≤ completed n (s+δ) :=
    Nat.le_floor ((div_le_iff₀' hN).mp (by linarith only [(abs_lt.mp hlt).2]))
  have he := hc (show dist ((J n ζ : ℝ)/population n) s < δ by rwa [Real.dist_eq])
  rw [Real.dist_eq] at he
  refine Or.inr ⟨J n ζ,hk,?_⟩
  let y := physicalMean z u (D.mixed.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1
  change ε ≤ |y - cutMean π z u s| at hζ
  change ε/2 < |y - cutMean π z u ((J n ζ : ℝ)/population n)|
  linarith only [hζ,he,abs_sub_le y (cutMean π z u ((J n ζ : ℝ)/population n)) (cutMean π z u s)]

theorem mix_physicalMean_integrable (C : Selector E Mix.Weight) {s : ℝ} (hs : 0 ≤ s)
    (hu : Measurable u) (bu : Integrable u π) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |physicalMean z u (D.mixed.targetLive C n ζ (completed n s))
        (ζ.2 (completed n s)).1 - cutMean π z u s|}) atTop (𝓝 0) := by
  refine D.mix_physicalMean_random C hu bu hs (fun n _ => completed n s) ?_ ε hε
  intro η hη
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp (grid_tendsto hs) η hη] with n hn
  rw [Real.dist_eq] at hn
  simp [hn.not_ge]

theorem fit_weight_random (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) {s : ℝ} (hs : 0 ≤ s) (J : ∀ n, TargetNoise M E n → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(J n ζ : ℝ)/population n - s|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    let C := Mix.fit z D.measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |(D.nextWeight C n ζ (J n ζ) : ℝ) - (Mix.value π z f g s : ℝ)|}) atTop (𝓝 0) := by
  intro C
  exact Mix.vector_lln (targetLaw M π)
    (fun n ζ j => physicalMean z (f j) (D.mixed.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1)
    (fun j => cutMean π z (f j) s) g hg
    (fun j => D.mix_physicalMean_random C (hf j) (bf j) hs J hJ) ε hε

theorem fit_tracksWeight_integrable (hf : ∀ j, Measurable (f j))
    (bf : ∀ j, Integrable (f j) π) (hg : Continuous g) :
    D.TracksWeight (Mix.fit z D.measurable_rank f hf g hg) (Mix.value π z f g) := by
  let C := Mix.fit z D.measurable_rank f hf g hg
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact Mix.vector_lln (targetLaw M π)
    (fun n ζ j => physicalMean z (f j) (D.mixed.targetLive C n ζ (completed n s))
      (ζ.2 (completed n s)).1) (fun j => cutMean π z (f j) s) g hg
    (fun j => D.mix_physicalMean_integrable C (le_of_lt hs) (hf j) (bf j))

variable [IsProbabilityMeasure π] {i : ℝ → Mix.Weight} {δ t : ℝ}

/-- Only the fitting features may be unbounded. The evidence and
posterior reports use the same bounded marks as before. -/
theorem MixInference.compare_integrable {D : Lift M π z K} (h : D.MixInference L)
    (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π) (hg : Continuous g) :
    D.MixComparison L (Mix.fit z D.measurable_rank f hf g hg) (Mix.value π z f g) := by
  have hi := D.continuous_value_integrable hf bf hg
  exact ⟨hi,D.fit_tracksWeight_integrable hf bf hg,D.clock_tracksWeight hi,h.continuous hi⟩

/-- The next fitted weight at the sampler's own first strict hit. -/
theorem fit_weight_stopped (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : D.MixStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Mix.fit z D.measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |(D.nextWeight C n ζ (D.mixed.targetIndex C L δ n ζ) : ℝ) -
        (Mix.value π z f g t : ℝ)|}) atTop (𝓝 0) :=
  D.fit_weight_random hf bf hg stop.positive.le _ (stop.consistent _) ε hε

end Menu.Lift

namespace TwinPeaks
open Menu

/-- At the sampler's own hit, freeze the next weight and evaluate a single
proposal against the fixed score-four cut. The bound is simultaneous for
both peak cores and all attempt positions. It concerns the fitted kernel,
without conditioning on the future choice of a parent or its score. -/
theorem mix_bridge_stopped {d : ℕ} {M : Model d}
    (D : Lift M unitDraw (RandomRank.scoreRank unitDraw score) (walks M.T)) {δ : ℝ}
    (stop : D.MixStopped score mixClock δ (-Real.log (3/4))) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M unitDraw n {ζ | ∃ (j : Fin M.T) (x : ℝ),
      x ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8) ∧
      ε ≤ |(Mix.kernel (D.nextWeight mixFit n ζ (D.mixed.targetIndex mixFit score δ n ζ))
        (fun b => walks M.T b j) x
        ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x)).toReal - 41/144|})
      atTop (𝓝 0) := by
  have hm := Mix.measurable_varianceFeatures measurable_feature
  have hi (j) : Integrable (Mix.varianceFeatures feature j) unitDraw := by
    obtain ⟨B,hB⟩ := Mix.bounded_varianceFeatures abs_feature_le j
    exact .of_bound (hm j).aestronglyMeasurable B (ae_of_all _ hB)
  have ht := D.fit_weight_stopped hm hi Mix.continuous_varianceWeight stop (2*ε) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨j,x,hx,h⟩
  let p := D.nextWeight mixFit n ζ (D.mixed.targetIndex mixFit score δ n ζ)
  change 2 * ε ≤ |p.val - (mixClock (-Real.log (3/4)) : ℝ)|
  rw [mixClock_two_peaks]
  rw [mix_bridge_weight _ _ hx,ENNReal.toReal_ofReal (div_nonneg p.2.1 (by norm_num))] at h
  change ε ≤ |p.val / 2 - 41/144| at h
  rw [show p.val / 2 - 41/144 = (p.val - 41/72)/2 by ring,abs_div,abs_two] at h
  linarith only [h]

end TwinPeaks
end ParticleReview
