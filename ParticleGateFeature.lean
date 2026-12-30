module

public import ParticleGateTracking
public import ParticleMenuSwitch
import ParticleAdaptiveOracle

/-! # A physical proposal vector from integrable survivor features

The next proposal vector is fitted after removing one victim. Uniform
control of each physical survivor mean allows the same fit immediately
after the first strict hit. Only the fitting features may be unbounded.
The total and posterior laws still concern bounded reports. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology NestedSampling
namespace ParticleReview
variable {d m r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Gate

def fit (z : E → ℝ) (hz : Measurable z) (f : Fin m → E → ℝ) (hf : ∀ j, Measurable (f j))
    (g : (Fin m → ℝ) → Fin r → Mix.Weight) (hg : Continuous g) :
    Menu.Selector E (Fin r → Mix.Weight) where
  c _ _ X o := g fun j => Menu.physicalMean z (f j) X o
  measurable n _ := hg.measurable.comp
    (Measurable.of_eval fun j => Menu.measurable_physicalMean hz (hf j) n)

def value (π : Measure E) (z : E → ℝ) (f : Fin m → E → ℝ)
    (g : (Fin m → ℝ) → Fin r → Mix.Weight) (s : ℝ) : Fin r → Mix.Weight :=
  g fun j => Menu.cutMean π z (f j) s

/-- A continuous function of finitely many convergent statistics converges
in outer probability, even when the sampling index is not measurable. -/
theorem dist_lln_at {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : Type*} [PseudoMetricSpace P]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → Fin m → ℝ) (a : Fin m → ℝ)
    (g : (Fin m → ℝ) → P) (hg : ContinuousAt g a)
    (h : ∀ j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |X n ω j - a j|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ dist (g (X n ω)) (g a)}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hsum : Tendsto (fun n => ∑ j : Fin m, μ n {ω | δ ≤ |X n ω j - a j|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ => h j δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le (μ n) _)
  by_contra hne
  simp only [mem_iUnion,mem_ofPred_eq,not_exists,not_le] at hne
  exact absurd hω (not_le.mpr (hd ((dist_pi_lt_iff hδ).mpr fun j => by
    simpa [Real.dist_eq] using hne j)))

end Gate

namespace Menu.Lift
variable {π : Measure E} {z u L : E → ℝ} {K : (Fin r → Mix.Weight) → Fin M.T → Kernel E E}
    (D : Lift M π z K) {f : Fin m → E → ℝ} {g : (Fin m → ℝ) → Fin r → Mix.Weight}

include D in
theorem vector_continuous_cutMean (hu : Measurable u) (bu : Integrable u π) :
    Continuous (cutMean π z u) := by
  rw [← funext (D.fluidLiveMean_eq_cutMean D.vector_measurable_rank hu)]
  rw [← D.map_prior] at bu
  exact continuous_fluidLiveMean_integrable M (hu.comp D.measurable_encode)
    (bu.comp_measurable D.measurable_encode)

include D in
theorem vector_continuous_value (hf : ∀ j, Measurable (f j))
    (bf : ∀ j, Integrable (f j) π) (hg : Continuous g) :
    Continuous (Gate.value π z f g) :=
  hg.comp (continuous_pi fun j => D.vector_continuous_cutMean (hf j) (bf j))

variable [D.Joint] [D.Stable] [F : D.LipschitzFamily] [MeasurableEq E]

/-- One exceptional event for every death through a fixed horizon. No
moment beyond integrability is required for the survivor feature. -/
theorem vector_physicalMean_uniform (C : Selector E (Fin r → Mix.Weight)) {H : ℝ} (hH : 0 ≤ H)
    (hu : Measurable u) (bu : Integrable u π) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ | ∃ k ≤ completed n H,
      ε < |physicalMean z u (D.targetLive C n ζ k) (ζ.2 k).1 -
        cutMean π z u ((k:ℝ)/population n)|}) atTop (𝓝 0) := by
  have hi : Integrable (u ∘ D.encode) M.prior := by
    rw [← D.map_prior] at bu
    exact bu.comp_measurable D.measurable_encode
  have ha := (D.rule C).survivorMean_uniform F.W (F.envelope C H) (D.vector_selects C H) hH
    (hu.comp D.measurable_encode) hi hε
  simp_rw [D.fluidLiveMean_eq_cutMean D.vector_measurable_rank hu] at ha
  refine D.transfer_prob C (X := fun n => {ω | ∃ k ≤ completed n H,
    ε < |(D.rule C).survivorMean n k ω (u ∘ D.encode) -
      cutMean π z u ((k:ℝ)/population n)|}) ?_ ?_ ?_
  · intro n
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun k => ?_
    by_cases hk : k ≤ completed n H
    · simp only [hk,true_and]
      have hm : Measurable (fun ζ : TargetNoise M E n =>
          physicalMean z u (D.targetLive C n ζ k) (ζ.2 k).1) :=
        (measurable_physicalMean D.vector_measurable_rank hu n).comp
          ((D.measurable_targetLive C n k).prodMk
            ((measurable_pi_apply k).comp measurable_snd).fst)
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hm.sub_const _))
    · simp [hk]
  · intro n ω h
    simp only [mem_ofPred_eq]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    change ε < |physicalMean z u (D.targetLive C n (D.inputs n ω) k)
      (ω.2 k).1 - cutMean π z u ((k:ℝ)/population n)| ↔ _
    rw [physicalMean,h.victim k,h.live k]
    rfl
  · refine (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top).mp ?_
    rw [ENNReal.toReal_zero]
    exact ha

/-- Random times need only be consistent in outer probability. -/
theorem vector_physicalMean_random (C : Selector E (Fin r → Mix.Weight)) (hu : Measurable u)
    (bu : Integrable u π) {s : ℝ} (hs : 0 ≤ s) (J : ∀ n, TargetNoise M E n → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(J n ζ : ℝ)/population n - s|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |physicalMean z u (D.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1 -
        cutMean π z u s|}) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    ((D.vector_continuous_cutMean hu bu).continuousAt (x := s)) (ε/2) (half_pos hε)
  have h := (hJ δ hδ).add
    (D.vector_physicalMean_uniform C (add_nonneg hs hδ.le) hu bu (ε/2) (half_pos hε))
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
  let y := physicalMean z u (D.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1
  change ε ≤ |y - cutMean π z u s| at hζ
  change ε/2 < |y - cutMean π z u ((J n ζ : ℝ)/population n)|
  linarith only [hζ,he,abs_sub_le y (cutMean π z u ((J n ζ : ℝ)/population n)) (cutMean π z u s)]

/-- Consistency at any consistent index, including the next-event order. -/
theorem fit_vector_random (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) {s : ℝ} (hs : 0 ≤ s) (J : ∀ n, TargetNoise M E n → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(J n ζ : ℝ)/population n - s|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.fit z D.vector_measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ dist (D.nextVector C n ζ (J n ζ)) (Gate.value π z f g s)}) atTop (𝓝 0) := by
  intro C
  exact Gate.dist_lln_at (targetLaw M π)
    (fun n ζ j => physicalMean z (f j) (D.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1)
    (fun j => cutMean π z (f j) s) g hg.continuousAt
    (fun j => D.vector_physicalMean_random C (hf j) (bf j) hs J hJ) ε hε

theorem fit_tracksVector (hf : ∀ j, Measurable (f j))
    (bf : ∀ j, Integrable (f j) π) (hg : Continuous g) :
    D.TracksVector (Gate.fit z D.vector_measurable_rank f hf g hg) (Gate.value π z f g) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  refine D.fit_vector_random hf bf hg (le_of_lt hs) (fun n _ => completed n s) ?_
  intro η hη
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp (grid_tendsto (le_of_lt hs)) η hη] with n hn
  rw [Real.dist_eq] at hn
  simp [hn.not_ge]

variable [IsProbabilityMeasure π] {i : ℝ → Fin r → Mix.Weight} {δ t : ℝ}

variable {D} in
theorem VectorInference.compare_integrable (h : D.VectorInference L)
    (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π) (hg : Continuous g) :
    D.VectorComparison L (Gate.fit z D.vector_measurable_rank f hf g hg) (Gate.value π z f g) := by
  have hi := D.vector_continuous_value hf bf hg
  exact ⟨hi,D.fit_tracksVector hf bf hg,D.clock_tracksVector hi,h.continuous hi⟩

/-- The vector used on the first event after the sampler's own strict hit. -/
theorem fit_vector_stopped (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : D.VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.fit z D.vector_measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ dist (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) (Gate.value π z f g t)})
      atTop (𝓝 0) :=
  D.fit_vector_random hf bf hg stop.positive.le _ (stop.consistent _) ε hε

end Menu.Lift
end ParticleReview
