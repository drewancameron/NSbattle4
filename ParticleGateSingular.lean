module

public import ParticleGateRaw
public import ParticleGateFeature
public import ParticleMixSingular

/-! # Adaptive proposals with unregularized physical covariance

A single zero-trace cut forces both coordinates to be constant on every
later strict cut. After any positive delay, clearance then gives exact
identity shape for every subsequent fit outside one exceptional event.
This handles intervals of discontinuity of the fitting map. At the
first zero trace the report comparison still holds, while convergence
of the next shape is left open. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
open Mix.Covariance

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {x y z L : E → ℝ}

namespace Gate

/-- Read both coordinates from the N−1 labels left by this deletion. -/
def rawFit (z : E → ℝ) (hz : Measurable z) (hx : Measurable x) (hy : Measurable y) :
    Menu.Selector E Shape where
  c _ _ X o := rawShape fun j => Menu.physicalMean z (features x y j) X o
  measurable n _ := measurable_rawShape.comp
    (Measurable.of_eval fun j => Menu.measurable_physicalMean hz (measurable_features hx hy j) n)

end Gate

namespace Menu.Lift
open Gate

section Borel
variable {r : ℕ}
variable {K : (Fin r → Mix.Weight) → Fin M.T → Kernel E E} (D : Lift M π z K)

structure BorelVectorComparison [IsProbabilityMeasure π] (L : E → ℝ)
    (C : Selector E (Fin r → Mix.Weight)) (i : ℝ → Fin r → Mix.Weight) : Prop where
  measurable : Measurable i
  regular : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt i s
  fitted : D.TracksVector C i
  reference : D.TracksVector (clock E i) i
  stopped : ∀ {δ : ℝ}, 0 < δ → ∃ t, D.VectorStopped L i δ t

theorem clock_tracksVector_ae {i : ℝ → Fin r → Mix.Weight}
    (hi : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt i s) :
    D.TracksVector (clock E i) i := by
  filter_upwards [hi,ae_restrict_mem measurableSet_Ioi] with s hc hs
  intro ε hε
  have ht := hc.tendsto.comp (grid_tendsto (le_of_lt hs))
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  change dist (i ((completed n s : ℝ) / population n)) (i s) < ε at hn
  simp [nextVector,clock,hn.not_ge]

end Borel

variable [IsProbabilityMeasure π] {K : Shape → Fin M.T → Kernel E E}
    (D : Lift M π z K)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)

include D hx hy bx by' in
theorem raw_shape_clock_regular :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ContinuousAt (Gate.value π z (features x y) rawShape) s := by
  let P := fun s => spreadAt π z x s + spreadAt π z y s = 0
  filter_upwards [Mix.ae_earlier P] with s hs
  by_cases h : P s
  · obtain ⟨t,ht,hts,hp⟩ := hs h
    apply (continuousAt_const (y := identityShape)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hts] with u hu
    exact rawShape_zero (D.flat_later hx hy bx by' ht.le hp (le_of_lt hu))
  have hc : Continuous (fun t j => cutMean π z (features x y j) t) :=
    continuous_pi fun j => D.vector_continuous_cutMean
      (measurable_features hx hy j) (integrable_features bx by' j)
  exact (continuousAt_rawShape (m := fun j => cutMean π z (features x y j) s) h).comp
    hc.continuousAt

variable [D.Joint] [D.Stable] [D.LipschitzFamily] [MeasurableEq E]

include bx by' in
/-- Uniform over every event after the delay, with its fresh deletion order. -/
theorem raw_shape_flat_rate {t s : ℝ} (ht : 0 ≤ t)
    (hp : spreadAt π z x t + spreadAt π z y t = 0) (hts : t < s) (p : ℕ) :
    let C := Gate.rawFit z D.vector_measurable_rank hx hy
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | ∃ k ≥ completed n s, D.nextVector C n ζ k ≠ identityShape}) atTop (𝓝 0) := by
  intro C
  obtain ⟨a,b,hc⟩ := D.flat_features hx hy bx by' ht hp
  have ha : r s < r t := Real.exp_lt_exp.mpr (neg_lt_neg hts)
  have hu := D.vector_clear_native_rate C (ht.trans hts.le) ha
    (fun u => x u = a ∧ y u = b)
    ((measurableSet_eq_fun hx measurable_const).inter (measurableSet_eq_fun hy measurable_const))
    hc p
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity)) hu
  rintro ζ ⟨k,hk,hne⟩
  exact ⟨k,hk,fun h => hne (rawShape_zero (physical_trace_zero z x y _ _ h))⟩

include bx by' in
/-- At any consistent index, a positive trace or an earlier zero trace
suffices for convergence of the next matrix. -/
theorem raw_shape_random {s : ℝ} (hs : 0 ≤ s)
    (hreg : spreadAt π z x s + spreadAt π z y s = 0 →
      ∃ t ≥ 0, t < s ∧ spreadAt π z x t + spreadAt π z y t = 0)
    (J : ∀ n, TargetNoise M E n → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ |(J n ζ : ℝ)/population n - s|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.rawFit z D.vector_measurable_rank hx hy
    Tendsto (fun n => targetLaw M π n
      {ζ | ε ≤ dist (D.nextVector C n ζ (J n ζ)) (Gate.value π z (features x y) rawShape s)})
      atTop (𝓝 0) := by
  intro C
  by_cases h : spreadAt π z x s + spreadAt π z y s = 0
  · obtain ⟨t,ht,hts,hp⟩ := hreg h
    obtain ⟨u,htu,hus⟩ := exists_between hts
    have hu := D.raw_shape_flat_rate hx hy bx by' ht hp htu 0
    have hm : Tendsto (fun n => targetLaw M π n
        {ζ | ∃ k ≥ completed n u, D.nextVector C n ζ k ≠ identityShape}) atTop (𝓝 0) := by
      simpa [ofReal_measureReal,C] using ENNReal.tendsto_ofReal hu
    have hb := (hJ _ (sub_pos.mpr hus)).add hm
    rw [add_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) fun n => (measure_mono ?_).trans (measure_union_le _ _)
    intro ζ hζ
    by_cases hj : s - u ≤ |(J n ζ : ℝ)/population n - s|
    · exact Or.inl hj
    have hN : 0 < population n := by unfold population; positivity
    have hk : completed n u ≤ J n ζ := by
      have hl : u ≤ (J n ζ : ℝ)/population n := by
        linarith only [(abs_lt.mp (not_le.mp hj)).1]
      exact Nat.floor_le_of_le ((le_div_iff₀' hN).mp hl)
    refine Or.inr ⟨_,hk,fun he => ?_⟩
    have hv : Gate.value π z (features x y) rawShape s = identityShape := rawShape_zero h
    rw [mem_ofPred_eq,he,hv,dist_self] at hζ
    exact hε.not_ge hζ
  exact Gate.dist_lln_at (targetLaw M π)
    (fun n ζ j => physicalMean z (features x y j) (D.targetLive C n ζ (J n ζ)) (ζ.2 (J n ζ)).1)
    (fun j => cutMean π z (features x y j) s) rawShape (continuousAt_rawShape h)
    (fun j => D.vector_physicalMean_random C (measurable_features hx hy j)
      (integrable_features bx by' j) hs J hJ) ε hε

include bx by' in
/-- On the first event after the strict hit, the fitted matrix converges
provided the crossing is away from the onset of zero trace. -/
theorem raw_shape_stopped {δ t : ℝ} {i : ℝ → Shape} (stop : D.VectorStopped L i δ t)
    (hreg : spreadAt π z x t + spreadAt π z y t = 0 →
      ∃ s ≥ 0, s < t ∧ spreadAt π z x s + spreadAt π z y s = 0)
    (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.rawFit z D.vector_measurable_rank hx hy
    Tendsto (fun n => targetLaw M π n {ζ | ε ≤ dist
      (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) (Gate.value π z (features x y) rawShape t)})
      atTop (𝓝 0) :=
  D.raw_shape_random hx hy bx by' stop.positive.le hreg _ (stop.consistent _) ε hε

include bx by' in
theorem raw_shape_tracksVector :
    D.TracksVector (Gate.rawFit z D.vector_measurable_rank hx hy)
      (Gate.value π z (features x y) rawShape) := by
  let P := fun s => spreadAt π z x s + spreadAt π z y s = 0
  filter_upwards [Mix.ae_earlier P,ae_restrict_mem measurableSet_Ioi] with s hs hs'
  refine D.raw_shape_random hx hy bx by' (le_of_lt hs') ?_ (fun n _ => completed n s) ?_
  · intro hp
    obtain ⟨t,ht,hts,h⟩ := hs hp
    exact ⟨t,ht.le,hts,h⟩
  · intro η hη
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp (grid_tendsto (le_of_lt hs')) η hη] with n hn
    rw [Real.dist_eq] at hn
    simp [hn.not_ge]

variable {D} in
/-- The report comparison allows the crossing to be the first zero trace. -/
theorem VectorInference.compare_raw_shape (h : D.VectorInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π) :
    D.BorelVectorComparison L (Gate.rawFit z D.vector_measurable_rank hx hy)
      (Gate.value π z (features x y) rawShape) := by
  have hm : Measurable (Gate.value π z (features x y) rawShape) :=
    measurable_rawShape.comp (Measurable.of_eval fun j =>
      (D.vector_continuous_cutMean (measurable_features hx hy j)
        (integrable_features bx by' j)).measurable)
  have hc := D.raw_shape_clock_regular hx hy bx by'
  have hr := D.clock_tracksVector_ae hc
  exact ⟨hm,hc,D.raw_shape_tracksVector hx hy bx by',hr,h hm hr⟩

end Menu.Lift
end ParticleReview
