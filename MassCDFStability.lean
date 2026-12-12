module

public import PriorMass
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Stability of strict and closed sublevels along weak record paths -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- Evaluate a moving section by pairing the physical measure with a unit
Dirac mass at the threshold. Portmanteau then uses one fixed set. -/
private theorem tendsto_section_mass {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)} {a : ι → ℝ} {b : ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 b)) (hne : ν ≠ 0)
    {S : Set (Point d × ℝ)} (hS : MeasurableSet S)
    (hbd : (ν : Measure (Point d)) ((fun x => (x,b)) ⁻¹' frontier S) = 0) :
    Tendsto (fun i => ((μ i) ((fun x => (x, a i)) ⁻¹' S) : ℝ))
      l (𝓝 (ν ((fun x => (x,b)) ⁻¹' S) : ℝ)) := by
  have he (p : ProbabilityMeasure (Point d)) (u : ℝ) (A : Set (Point d × ℝ)) (hm : MeasurableSet A) :
      (p.prod (diracProba u) : Measure (Point d × ℝ)) A =
        (p : Measure (Point d)) ((fun x => (x,u)) ⁻¹' A) := by
    rw [ProbabilityMeasure.toMeasure_prod, show (diracProba u : Measure ℝ) = Measure.dirac u from rfl, Measure.prod_dirac,
      Measure.map_apply measurable_prodMk_right hm]
  have hb : (ν.normalize.prod (diracProba b) : Measure _) (frontier S) = 0 := by
    rw [he _ _ _ isClosed_frontier.measurableSet, ν.toMeasure_normalize_eq_of_nonzero hne,
      Measure.smul_apply, hbd, smul_zero]
  have hj := ProbabilityMeasure.continuous_prod.tendsto (ν.normalize, diracProba b) |>.comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hμ hne).prodMk_nhds
      ((continuous_diracProba.tendsto b).comp ha))
  have hs := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hj hb
  change Tendsto (fun i => ((μ i).normalize.prod (diracProba (a i)) : Measure _) S) l
    (𝓝 ((ν.normalize.prod (diracProba b) : Measure _) S)) at hs
  simp only [he _ _ _ hS, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hs
  have hs' := (ENNReal.tendsto_toNNReal (ENNReal.coe_ne_top)).comp hs
  simp only [Function.comp_def, ENNReal.toNNReal_coe] at hs'
  have hval := NNReal.continuous_coe.continuousAt.tendsto.comp (hμ.mass.mul hs')
  simpa only [Function.comp_def, ← FiniteMeasure.self_eq_mass_mul_normalize] using hval

/-- Joint continuity in the finite measure and its mass threshold, including
when the approximating measures charge that threshold. -/
theorem tendsto_mass_sublevels (M : Model d) {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)} {a : ι → ℝ} {b : ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 b)) (hne : ν ≠ 0)
    (hz : (ν : Measure (Point d)) {x | M.mass x = b} = 0) :
    Tendsto (fun i => ((μ i) {x | M.mass x ≤ a i} : ℝ)) l (𝓝 (ν {x | M.mass x ≤ b} : ℝ)) ∧
    Tendsto (fun i => ((μ i) {x | M.mass x < a i} : ℝ)) l (𝓝 (ν {x | M.mass x < b} : ℝ)) := by
  have hc := M.continuous_mass.comp (continuous_fst (Y := ℝ))
  constructor
  · exact tendsto_section_mass hμ ha hne (isClosed_le hc continuous_snd).measurableSet
      (measure_mono_null (preimage_mono (frontier_le_subset_eq hc continuous_snd)) hz)
  · exact tendsto_section_mass hμ ha hne (isOpen_lt hc continuous_snd).measurableSet
      (measure_mono_null (preimage_mono (frontier_lt_subset_eq hc continuous_snd)) hz)

/-- Uniform weak convergence of continuous physical record paths gives uniform
convergence of both CDF conventions over time and threshold. -/
theorem tendstoUniformly_record_massCDF (M : Model d) {H : ℝ}
    {p : ℕ → C(ClockInterval H, FiniteMeasure (Point d))}
    {v : C(ClockInterval H, FiniteMeasure (Point d))} (hp : Tendsto p atTop (𝓝 v))
    (hne : ∀ t, v t ≠ 0) (hz : ∀ t (a : Icc (0 : ℝ) 1),
      (v t : Measure (Point d)) {x | M.mass x = (a : ℝ)} = 0) :
    TendstoUniformly (fun n (z : ClockInterval H × Icc (0 : ℝ) 1) =>
      (p n z.1 {x | M.mass x ≤ z.2} : ℝ)) (fun z => (v z.1 {x | M.mass x ≤ z.2} : ℝ)) atTop ∧
    TendstoUniformly (fun n (z : ClockInterval H × Icc (0 : ℝ) 1) =>
      (p n z.1 {x | M.mass x < z.2} : ℝ)) (fun z => (v z.1 {x | M.mass x < z.2} : ℝ)) atTop := by
  simp only [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  rw [← forall_and]
  rintro ⟨t,a⟩
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 (t,a)
  have ht : Tendsto (fun z : ℕ × (ClockInterval H × Icc (0 : ℝ) 1) => z.2.1) L (𝓝 t) :=
    continuous_fst.continuousAt.tendsto.comp tendsto_snd
  have ha : Tendsto (fun z : ℕ × (ClockInterval H × Icc (0 : ℝ) 1) => (z.2.2 : ℝ)) L (𝓝 (a : ℝ)) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto (t,a)).comp tendsto_snd
  have hv := tendsto_mass_sublevels M (v.continuous.continuousAt.tendsto.comp ht) ha (hne t) (hz t a)
  have hmov := tendsto_mass_sublevels M (continuous_eval.continuousAt.tendsto.comp
    ((hp.comp tendsto_fst).prodMk_nhds ht)) ha (hne t) (hz t a)
  exact ⟨(hv.1.prodMk_nhds hmov.1).mono_right (nhds_le_uniformity _),
    (hv.2.prodMk_nhds hmov.2).mono_right (nhds_le_uniformity _)⟩

end NestedSampling
