module

public import ParticleObservableLLN

/-! # Uniform weak convergence of the completed historical and live measures -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- The physical historical measure immediately after the last completed event. -/
def completedRecordMeasure (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    FiniteMeasure (Point d) :=
  recordMeasureAt M n ω ((completed n t : ℝ) / population n)

theorem integral_completedRecordMeasure (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d →ᵇ ℝ) :
    (∫ x, f x ∂(completedRecordMeasure M n ω t : Measure _)) = recordMean M n ω (completed n t) f := by
  let k := completed n t
  have hN : 0 < population n := by unfold population; positivity
  have hk : population n * (k / population n) = k := by field_simp
  change (∫ x, f x ∂(recordMeasureAt M n ω (k / population n) : Measure _)) = recordMean M n ω k f
  rw [integral_recordMeasureAt M n ω (div_nonneg (Nat.cast_nonneg k) hN.le)]
  simp [recordAt, completed, hk]

private def completedTime {H : ℝ} (n : ℕ) (s : ClockInterval H) : ClockInterval H :=
  let hN : 0 < population n := by unfold population; positivity
  ⟨completed n s / population n, div_nonneg (Nat.cast_nonneg _) hN.le, le_trans
    ((div_le_iff₀ hN).mpr (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN.le s.2.1))) s.2.2⟩

private theorem dist_completedTime_le {H : ℝ} (n : ℕ) (s : ClockInterval H) :
    dist s (completedTime n s) ≤ 1 / population n := by
  have hN : 0 < population n := by unfold population; positivity
  change |(s : ℝ) - (completed n s : ℝ) / population n| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN).mpr
    (by rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN.le s.2.1)))),
    le_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne', mul_comm]
  unfold completed
  linarith [Nat.lt_floor_add_one (population n * (s : ℝ))]

/-- On a compact horizon the graphs of the two completed measure processes
lie in any open neighborhood of the deterministic graph with probability
tending to one. Both measure coordinates carry their weak topologies. -/
theorem completedMeasureLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (U : Set (ClockInterval H × FiniteMeasure (Point d) × ProbabilityMeasure (Point d)))
    (hU : IsOpen U)
    (hgraph : ∀ t, (t, fluidRecordPath M hH t, strictTrimProbability M (fluidRecordPath M hH t)
      (fluidCutoffPath H t) (fluidRecordPath_cut_mass M hH t)) ∈ U) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      (t, completedRecordMeasure M n ω t, liveProbability M.toSamplerData n ω (completed n t)) ∉ U})
      atTop (𝓝 0) := by
  let p := fluidRecordPath M hH
  let q := fluidCutoffPath H
  have hdom (t : ClockInterval H) : M.prior ≤ (p t : Measure _) := prior_le_fluidRecordLaw M t.2.1
  have hz (t : ClockInterval H) (a : Icc (0 : ℝ) 1) : (p t : Measure _) {x | M.mass x = a} = 0 := by
    let := nullSingleton_fluidRecordLaw_mass M t
    exact (Measure.map_apply M.measurable_mass (measurableSet_singleton (a:ℝ))).symm.trans
      (measure_singleton (μ := (fluidRecordLaw M t).map M.mass) (a:ℝ))
  apply record_concentration_transfer M p (fluidRecordPath_concentration M hH)
  intro row hr ω hp hinj
  let pair (z : ℕ × ClockInterval H) := (z.2, completedRecordMeasure M (row z.1) (ω z.1) z.2,
    liveProbability M.toSamplerData (row z.1) (ω z.1) (completed (row z.1) z.2))
  have hnear (t : ClockInterval H) : pair ⁻¹' U ∈ (atTop : Filter ℕ) ×ˢ 𝓝 t := by
    let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
    have ht : Tendsto (fun z : ℕ × ClockInterval H => z.2) L (𝓝 t) := tendsto_snd
    have hj : Tendsto (fun z : ℕ × ClockInterval H => z.1) L atTop := tendsto_fst
    have hsmall : Tendsto (fun z : ℕ × ClockInterval H => 1 / population (row z.1)) L (𝓝 0) :=
      (Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
        tendsto_natCast_atTop_atTop) _).comp (hr.comp hj)
    have hgrid := ht.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun z => dist_completedTime_le (row z.1) z.2) hsmall)
    have hrec := continuous_eval.continuousAt.tendsto.comp ((hp.comp hj).prodMk_nhds hgrid)
    have hl := tendsto_liveProbability_of_recordPath M row hr ω hp hdom hz
      (fluidRecordPath_cut_mass M hH) hinj hj ht
    exact (ht.prodMk_nhds (hrec.prodMk_nhds hl)) (hU.mem_nhds (hgraph t))
  have hall : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝ˢ (univ : Set (ClockInterval H)), pair z ∈ U :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun t _ => hnear t
  filter_upwards [hall.curry] with i hi
  rintro ⟨t, hbad⟩
  exact hbad (hi.self_of_nhdsSet t (mem_univ t))

end NestedSampling
