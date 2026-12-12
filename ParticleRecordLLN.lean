module

public import RecordPathRecovery
public import BirthNoiseLimit
public import SurvivorDriftLimit
public import RecordLawCompactness
public import Mathlib.MeasureTheory.Function.Floor

/-! # Identification of the historical record law from the actual survivor drift -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

private def rowPrediction (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) (s : ℝ) : ℝ :=
  let k := completed n s
  survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f

/-- A limit path in the support solves the weak equation test by test. The
approximating physical runs may depend on the test and the endpoint. -/
private theorem identify_record_path (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    {Q : ProbabilityMeasure C(ClockInterval H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q))
    (p : C(ClockInterval H, FiniteMeasure (Point d))) (hp : p ∈ (Q : Measure _).support)
    (hpath : p ∈ recordPathConstraints H)
    (hinit : (p ⟨0, le_rfl, hH⟩ : Measure (Point d)) = M.prior)
    (q : C(ClockInterval H, Icc (0 : ℝ) 1))
    (hu : ∀ s, (p s : Measure (Point d)).real {x | M.mass x < q s} = 1)
    (hz : ∀ (s : ClockInterval H) (b : ℝ), (p s : Measure _) {x | M.mass x = b} = 0) :
    p = fluidRecordPath M hH := by
  let ν (s : ℝ) : Measure (Point d) := p (projIcc 0 H hH s)
  let a (s : ℝ) : ℝ := q (projIcc 0 H hH s)
  have hν (s : ClockInterval H) : ν s = (p s : Measure _) := by simp [ν]
  have ha (s : ClockInterval H) : a s = q s := by simp [a]
  have hdom (s : ClockInterval H) : M.prior ≤ (p s : Measure (Point d)) := by
    rw [← hinit]
    exact hpath.2 _ _ s.2.1
  have hw (t : ClockInterval H) (f : Point d →ᵇ ℝ) :
      (∫ x, f x ∂ν t) = (∫ x, f x ∂M.prior) +
        ∫ s in 0..(t:ℝ), ∫ x, cutTest M (a s) (replacementTest M (a s) f) x ∂ν s := by
    let err := fun n (ω : Noise M.toSamplerData n) =>
      recordAt M n ω t f - recordAt M n ω 0 f - ∫ s in 0..(t:ℝ), rowPrediction M n ω f s
    obtain ⟨n, ω, hn, hconv, htie, herr⟩ :=
      exists_runs_tendsto_of_mem_recordPathLimit_support M row hr hlim hp
        _ (ae_injOn_mass_recordedSites M) err (fun _ hε =>
          recordAt_survivorResidual_tail M t.2.1 f f.continuous.measurable f.norm_coe_le_norm hε)
    have heval (s : ClockInterval H) : Tendsto (fun i => recordAt M (n i) (ω i) s f)
        atTop (𝓝 (∫ x, f x ∂ν s)) := by
      have hv := ((FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp
        (continuous_eval_const s)).continuousAt.tendsto.comp hconv
      change Tendsto (fun i => ∫ x, f x ∂(recordMeasureAt M (n i) (ω i) s : Measure _))
        atTop (𝓝 (∫ x, f x ∂(p s : Measure _))) at hv
      simpa only [hν, integral_recordMeasureAt M _ _ s.2.1] using hv
    have hint : Tendsto (fun i => ∫ s in 0..(t : ℝ), rowPrediction M (n i) (ω i) f s) atTop
        (𝓝 (∫ s in 0..(t:ℝ), ∫ x, cutTest M (a s) (replacementTest M (a s) f) x ∂ν s)) := by
      simp only [intervalIntegral.integral_of_le t.2.1]
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro i
        have hc : Measurable (completed (n i)) := (measurable_const.mul measurable_id).nat_floor
        let F (k : ℕ) := survivorBirthMean M.toSamplerData (live M.toSamplerData (n i) (ω i) k)
          ((ω i).2 k).1 f
        exact ((Measurable.of_discrete (f := F)).comp hc).aestronglyMeasurable
      · exact integrable_const _
      · intro i
        exact ae_of_all _ fun s => abs_survivorBirthMean_le M.toSamplerData _ _ _
          f.norm_coe_le_norm
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        let u : ClockInterval H := ⟨s, hs.1.le, hs.2.trans t.2.2⟩
        have hA := measurableSet_lt M.measurable_mass (measurable_const (a := (q u : ℝ)))
        change Tendsto _ _ (𝓝 (∫ x, cutTest M (a u) (replacementTest M (a u) f) x ∂ν u))
        rw [ha, hν]
        change Tendsto _ _ (𝓝 (∫ x, ({x | M.mass x < q u}.indicator
          (replacementTest M (q u) f)) x ∂(p u : Measure _)))
        rw [integral_indicator hA]
        exact
          (tendstoUniformly_survivorBirthMean_of_recordPath M n hn ω hconv hdom
            (fun s b => hz s b) hu htie f).tendsto_at u
    let o : ClockInterval H := ⟨0, le_rfl, hH⟩
    have he0 := heval o
    rw [hν, hinit] at he0
    have hbalance := tendsto_nhds_unique (((heval t).sub he0).sub hint) herr
    linarith only [hbalance]
  have hsol := weakInflow_eq_fluidRecordLaw M (ν := ν) (q := a) hH
    (fun s _ => by dsimp [ν]; infer_instance)
    (fun f => by simp only [hν]; exact
      (FiniteMeasure.continuous_integral_boundedContinuousFunction f).comp p.continuous)
    (fun s hs => (hν ⟨s, hs⟩).symm ▸ hdom ⟨s, hs⟩)
    (fun s hs => by rw [show ν s = _ from hν ⟨s, hs⟩, FiniteMeasure.measureReal_eq_coe_coeFn]
                    exact hpath.1 ⟨s, hs⟩)
    (fun s hs => (q (projIcc 0 H hH s)).2)
    (fun s hs => by rw [show ν s = _ from hν ⟨s, hs⟩, show a s = _ from ha ⟨s, hs⟩]
                    exact hu ⟨s, hs⟩)
    (fun t ht f => hw ⟨t, ht⟩ f)
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact (hν t).symm.trans (hsol t t.2).1

/-- Every subsequential path law is concentrated on the explicit fluid solution. -/
theorem recordPathLimit_eq_dirac_fluid (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    {Q : ProbabilityMeasure C(ClockInterval H, FiniteMeasure (Point d))}
    (hlim : Tendsto (fun j => recordPathLaw M (row j) H) atTop (𝓝 Q)) :
    Q = diracProba (fluidRecordPath M hH) := by
  have hae : ∀ᵐ p ∂(Q : Measure _), p = fluidRecordPath M hH := by
    filter_upwards [ae_mem_recordPathLimit_support M hH row hlim,
      ae_recordPathConstraints_of_tendsto M H row hlim,
      ae_recordPathLimit_initial M hH row hr hlim,
      ae_recordPathLimit_diffuse M hH row hr hlim,
      ae_recordPathLimit_continuous_quantile M hH row hr hlim] with p hp hc hi hz hq
    obtain ⟨q, hu, -⟩ := hq
    exact identify_record_path M hH row hr hlim p hp hc hi q hu hz
  let X := C(ClockInterval H, FiniteMeasure (Point d))
  let μ : Measure X := Q
  have hmap : μ.map id = μ.map (fun _ : X => fluidRecordPath M hH) :=
    Measure.map_congr hae
  apply Subtype.ext
  change μ = Measure.dirac (fluidRecordPath M hH)
  simpa [μ] using hmap


/-- The interpolated physical record laws converge weakly on the continuous path
space on every fixed horizon, including zero. -/
theorem tendsto_recordPathLaw_fluid (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => recordPathLaw M n H) atTop (𝓝 (diracProba (fluidRecordPath M hH))) :=
  tendsto_recordPathLaw_of_identification M hH _ fun row hr _ hl =>
    recordPathLimit_eq_dirac_fluid M hH row hr hl

/-- Uniform weak convergence in row probability of the interpolated records. -/
theorem fluidRecordPath_concentration (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (U : Set C(ClockInterval H, FiniteMeasure (Point d))) (hU : IsOpen U)
    (hp : fluidRecordPath M hH ∈ U) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | recordMeasurePath M n ω H ∉ U})
      atTop (𝓝 0) :=
  tendsto_runLaw_recordMeasurePath_compl M _ (tendsto_recordPathLaw_fluid M hH) hU hp

/-- The deterministic unit quantile on the physical time interval. -/
def fluidCutoffPath (H : ℝ) : C(ClockInterval H, Icc (0 : ℝ) 1) :=
  ⟨fun t => ⟨r t, (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩,
    (Real.continuous_exp.comp continuous_subtype_val.neg).subtype_mk _⟩

theorem fluidRecordPath_cut_mass (M : Model d) {H : ℝ} (hH : 0 ≤ H) (t : ClockInterval H) :
    (fluidRecordPath M hH t : Measure _).real {x | M.mass x < fluidCutoffPath H t} = 1 :=
  (borelInflow_fluidRecordLaw M H).2 t t.2

theorem fluidRecordPath_integral_cut (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (t : ClockInterval H) (f : Point d → ℝ) :
    (∫ x in {x | M.mass x < fluidCutoffPath H t}, f x ∂(fluidRecordPath M hH t : Measure _)) =
      fluidLiveMean M t f := by
  rw [← integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
  change (∫ x, cutTest M (r t) f x ∂fluidRecordLaw M t) = _
  rw [integral_fluidRecordLaw, fluidRecordMean_cutTest]

end NestedSampling
