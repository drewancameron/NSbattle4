module

public import ParticleMixClear
public import ParticleMixFlat

/-! # Unregularized covariance weights on arbitrary square-integrable features

There is at most one first time of zero trace. After any zero-trace cut
both features are constant almost everywhere in its interior. Wait any
positive amount of fluid time and all live labels then stay in that
interior with probability tending to one faster than every inverse
population power. This proves tracking even if the raw weight function
is discontinuous at the limiting moments on a whole interval. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview

/-- For each fixed predicate, at most its first positive occurrence
has no earlier positive witness. No measurability of P is needed. -/
theorem Mix.ae_earlier (P : ℝ → Prop) :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), P s → ∃ t > 0, t < s ∧ P t := by
  let A := {s : ℝ | 0 < s ∧ P s ∧ ¬ ∃ t > 0, t < s ∧ P t}
  have hs : A.Subsingleton := by
    intro s hs t ht
    rcases lt_trichotomy s t with h | h | h
    · exact (ht.2.2 ⟨s,hs.1,h,hs.2.1⟩).elim
    · exact h
    · exact (hs.2.2 ⟨t,ht.1,h,ht.2.1⟩).elim
  have ha : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ A :=
    measure_eq_zero_iff_ae_notMem.mp (hs.countable.measure_zero volume)
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem measurableSet_Ioi] with s h hp
  exact fun hP => not_not.mp fun hn => h ⟨hp,hP,hn⟩

namespace Menu.Lift
open Mix.Covariance
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L x y : E → ℝ}
    {K : Bool → Fin M.T → Kernel E E} (D : Lift M π z K)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)

include D hx hy bx by' in
/-- The fluid weight can jump at the onset of a flat cut. At any
strictly later point it is locally constant. -/
theorem raw_clock_regular :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ContinuousAt (Mix.value π z (features x y) raw) s := by
  let P := fun s => spreadAt π z x s + spreadAt π z y s = 0
  filter_upwards [Mix.ae_earlier P] with s hs
  by_cases h : P s
  · obtain ⟨t,ht,hts,hp⟩ := hs h
    apply (continuousAt_const (y := (⟨1/2,by constructor <;> norm_num⟩ : Mix.Weight))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hts] with u hu
    exact Subtype.ext (raw_zero (D.flat_later hx hy bx by' ht.le hp (le_of_lt hu)))
  have hc : Continuous (fun t j => cutMean π z (features x y j) t) :=
    continuous_pi fun j => D.continuous_cutMean_integrable
      (measurable_features hx hy j) (integrable_features bx by' j)
  exact (continuousAt_raw (m := fun j => cutMean π z (features x y j) s) h).comp hc.continuousAt

variable [MeasurableEq E]

include bx by' in
/-- After the flat cut the fitted probability is exactly one half
simultaneously at every later index, outside one small event per row. -/
theorem raw_flat_rate {t s : ℝ} (ht : 0 ≤ t)
    (hp : spreadAt π z x t + spreadAt π z y t = 0) (hts : t < s) (p : ℕ) :
    let C := Mix.borelFit z D.measurable_rank (features x y) (measurable_features hx hy)
      raw measurable_raw
    Tendsto (fun n => population n ^ p * (targetLaw M π n).real
      {ζ | ∃ k ≥ completed n s, (D.nextWeight C n ζ k : ℝ) ≠ 1/2}) atTop (𝓝 0) := by
  intro C
  obtain ⟨a,b,hc⟩ := D.flat_features hx hy bx by' ht hp
  have ha : r s < r t := Real.exp_lt_exp.mpr (neg_lt_neg hts)
  have hu := D.mix_clear_native_rate C (ht.trans hts.le) ha (fun u => x u = a)
    (measurableSet_eq_fun hx measurable_const) (hc.mono fun _ h hlt => (h hlt).1) p
  refine squeeze_zero (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity)) hu
  rintro ζ ⟨k,hk,hne⟩
  exact ⟨k,hk,fun h => hne (raw_fit_constant D.measurable_rank hx hy n k _ _ h)⟩

include bx by' in
theorem raw_tracksWeight :
    D.TracksWeight (Mix.borelFit z D.measurable_rank (features x y)
      (measurable_features hx hy) raw measurable_raw) (Mix.value π z (features x y) raw) := by
  let C := Mix.borelFit z D.measurable_rank (features x y) (measurable_features hx hy)
    raw measurable_raw
  let P := fun s => spreadAt π z x s + spreadAt π z y s = 0
  filter_upwards [Mix.ae_earlier P,ae_restrict_mem measurableSet_Ioi] with s hs hs'
  by_cases h : P s
  · obtain ⟨t,ht,hts,hp⟩ := hs h
    have hu := D.raw_flat_rate hx hy bx by' ht.le hp hts 0
    have hm : Tendsto (fun n => targetLaw M π n
        {ζ | ∃ k ≥ completed n s, (D.nextWeight C n ζ k : ℝ) ≠ 1/2}) atTop (𝓝 0) := by
      simpa [ofReal_measureReal,C] using ENNReal.tendsto_ofReal hu
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
      (fun _ => bot_le) fun n => measure_mono ?_
    intro ζ hζ
    refine ⟨_,le_rfl,fun he => ?_⟩
    change ε ≤ |(D.nextWeight C n ζ (completed n s) : ℝ) -
      (Mix.value π z (features x y) raw s : ℝ)| at hζ
    have hv : (Mix.value π z (features x y) raw s : ℝ) = 1/2 := raw_zero h
    rw [he,hv,sub_self,abs_zero] at hζ
    exact hε.not_ge hζ
  exact Mix.vector_lln_at (targetLaw M π)
    (fun n ζ j => physicalMean z (features x y j) (D.mixed.targetLive C n ζ (completed n s))
      (ζ.2 (completed n s)).1) (fun j => cutMean π z (features x y j) s) raw
    (continuousAt_raw h) (fun j => D.mix_physicalMean_integrable C (le_of_lt hs')
      (measurable_features hx hy j) (integrable_features bx by' j))

/-- No ridge and no nondegeneracy assumption at any time, including the stop. -/
theorem MixInference.compare_raw_L2 {D : Lift M π z K} (h : D.MixInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π) :
    D.BorelComparison L
      (Mix.borelFit z D.measurable_rank (features x y) (measurable_features hx hy) raw measurable_raw)
      (Mix.value π z (features x y) raw) := by
  have hm : Measurable (Mix.value π z (features x y) raw) :=
    measurable_raw.comp (Measurable.of_eval fun j =>
      (D.continuous_cutMean_integrable (measurable_features hx hy j)
        (integrable_features bx by' j)).measurable)
  have hc := D.raw_clock_regular hx hy bx by'
  have hr := D.clock_tracksWeight_ae hc
  exact ⟨hm,hc,D.raw_tracksWeight hx hy bx by',hr,h hm hr⟩

end Menu.Lift
end ParticleReview
