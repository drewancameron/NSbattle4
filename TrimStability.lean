module

public import MassCDFStability
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Stability of strict trims and of allocations on the cutoff level -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace NestedSampling
variable {d : ℕ}

private def weighted (μ : FiniteMeasure (Point d)) (g : Point d →ᵇ ℝ≥0) :
    FiniteMeasure (Point d) :=
  ⟨(μ : Measure _).withDensity (fun x => (g x : ℝ≥0∞)),
    isFiniteMeasure_withDensity (g.lintegral_lt_top_of_nnreal _).ne⟩

private theorem tendsto_weighted {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (hμ : Tendsto μ l (𝓝 ν)) (g : Point d →ᵇ ℝ≥0) :
    Tendsto (fun i => weighted (μ i) g) l (𝓝 (weighted ν g)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  have heq (v : FiniteMeasure (Point d)) :
      (∫⁻ x, (f x : ℝ≥0∞) ∂(weighted v g : Measure _)) = ∫⁻ x, ((g*f) x : ℝ≥0∞) ∂(v : Measure _) := by
    rw [weighted, FiniteMeasure.toMeasure_mk, lintegral_withDensity_eq_lintegral_mul _
      g.measurable_coe_ennreal_comp f.measurable_coe_ennreal_comp]
    simp
  simp only [heq]
  exact FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ _

private theorem tendsto_mass_sections (M : Model d) {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)} {a : ι → ℝ} {b : ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 b))
    (hz : (ν : Measure (Point d)) {x | M.mass x = b} = 0) :
    Tendsto (fun i => ((μ i) {x | M.mass x ≤ a i} : ℝ)) l (𝓝 (ν {x | M.mass x ≤ b} : ℝ)) ∧
    Tendsto (fun i => ((μ i) {x | M.mass x < a i} : ℝ)) l (𝓝 (ν {x | M.mass x < b} : ℝ)) := by
  by_cases hne : ν = 0
  · subst ν
    have htot : Tendsto (fun i => ((μ i).mass : ℝ)) l (𝓝 0) := by
      simpa [Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp hμ.mass
    have h (A : ι → Set (Point d)) : Tendsto (fun i => ((μ i) (A i) : ℝ)) l (𝓝 0) :=
      squeeze_zero (fun _ => NNReal.coe_nonneg _) (fun i => (μ i).apply_le_mass (A i)) htot
    simpa using And.intro (h (fun i => {x | M.mass x ≤ a i})) (h (fun i => {x | M.mass x < a i}))
  · exact tendsto_mass_sublevels M hμ ha hne hz

/-- Moving restrictions converge weakly at a diffuse limiting level. A positive
boundary allocation may occupy any part of the approximating cutoff level. -/
theorem tendsto_allocatedTrim (M : Model d) {ι : Type*} {l : Filter ι}
    {μ τ : ι → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)} {a : ι → ℝ} {b : ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 b))
    (hz : (ν : Measure (Point d)) {x | M.mass x = b} = 0)
    (hlo : ∀ i, (μ i : Measure _).restrict {x | M.mass x < a i} ≤ (τ i : Measure _))
    (hhi : ∀ i, (τ i : Measure _) ≤ (μ i : Measure _).restrict {x | M.mass x ≤ a i}) :
    Tendsto τ l (𝓝 (ν.restrict {x | M.mass x < b})) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
  intro g
  have hw := tendsto_weighted hμ g
  have hzero : (weighted ν g : Measure _) {x | M.mass x = b} = 0 :=
    withDensity_absolutelyContinuous _ _ hz
  obtain ⟨hc, hs⟩ := tendsto_mass_sections M hw ha hzero
  have hval (v : FiniteMeasure (Point d)) {A : Set (Point d)} (hA : MeasurableSet A) :
      ENNReal.ofReal (weighted v g A : ℝ) = ∫⁻ x in A, (g x : ℝ≥0∞) ∂(v : Measure _) := by
    rw [ENNReal.ofReal_coe_nnreal, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact withDensity_apply _ hA
  have hlt a := measurableSet_lt M.measurable_mass (measurable_const (a := a))
  have hle a := measurableSet_le M.measurable_mass (measurable_const (a := a))
  have hclosed := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  have hstrict := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
  simp only [Function.comp_def, hval _ (hle _)] at hclosed
  simp only [Function.comp_def, hval _ (hlt _)] at hstrict
  have hall : ∀ᵐ x ∂(ν : Measure _), M.mass x ≠ b := by simpa only [ae_iff, not_not] using hz
  have heq : (ν : Measure _).restrict {x | M.mass x ≤ b} =
      (ν : Measure _).restrict {x | M.mass x < b} := by
    apply Measure.restrict_congr_set
    filter_upwards [hall] with x hx
    exact propext ⟨fun h => lt_of_le_of_ne h hx, fun h => h.le⟩
  rw [heq] at hclosed
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hstrict hclosed
    (fun i => lintegral_mono' (hlo i) le_rfl) (fun i => lintegral_mono' (hhi i) le_rfl)

/-- In particular, the strict trim in S1 (25) converges without allocating
any cutoff atom. -/
theorem tendsto_strictTrim (M : Model d) {ι : Type*} {l : Filter ι}
    {μ : ι → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)} {a : ι → ℝ} {b : ℝ}
    (hμ : Tendsto μ l (𝓝 ν)) (ha : Tendsto a l (𝓝 b))
    (hz : (ν : Measure (Point d)) {x | M.mass x = b} = 0) :
    Tendsto (fun i => (μ i).restrict {x | M.mass x < a i}) l (𝓝 (ν.restrict {x | M.mass x < b})) :=
  tendsto_allocatedTrim M hμ ha hz (fun _ => le_rfl)
    (fun i => Measure.restrict_mono_set _ (fun x (hx : M.mass x < a i) => le_of_lt hx))

/-- Strictly trimming a weakly continuous record along a continuous cutoff is
weakly continuous when the record gives each current level zero mass. -/
theorem continuous_strictTrim (M : Model d) {H : ℝ}
    (v : C(ClockInterval H, FiniteMeasure (Point d))) (q : C(ClockInterval H, ℝ))
    (hz : ∀ t, (v t : Measure _) {x | M.mass x = q t} = 0) :
    Continuous (fun t => (v t).restrict {x | M.mass x < q t}) :=
  continuous_iff_continuousAt.mpr fun t => tendsto_strictTrim M
    (v.continuous.tendsto t) (q.continuous.tendsto t) (hz t)

/-- S1 Lemma 6, uniformly on a compact time horizon, for every signed bounded
continuous test. The allocation at the cutoff may depend on the row and time
and need not have a continuous path. -/
theorem tendstoUniformly_integral_allocatedTrim (M : Model d) {H : ℝ}
    {p : ℕ → C(ClockInterval H, FiniteMeasure (Point d))}
    {v : C(ClockInterval H, FiniteMeasure (Point d))} (hp : Tendsto p atTop (𝓝 v))
    {a : ℕ → ClockInterval H → ℝ} {q : C(ClockInterval H, ℝ)}
    (ha : TendstoUniformly a q atTop)
    (hz : ∀ t, (v t : Measure _) {x | M.mass x = q t} = 0)
    {τ : ℕ → ClockInterval H → FiniteMeasure (Point d)}
    (hlo : ∀ n t, (p n t : Measure _).restrict {x | M.mass x < a n t} ≤ (τ n t : Measure _))
    (hhi : ∀ n t, (τ n t : Measure _) ≤ (p n t : Measure _).restrict {x | M.mass x ≤ a n t})
    (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun n t => ∫ x, f x ∂(τ n t : Measure _))
      (fun t => ∫ x in {x | M.mass x < q t}, f x ∂(v t : Measure _)) atTop := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
  have ht : Tendsto (fun z : ℕ × ClockInterval H => z.2) L (𝓝 t) := tendsto_snd
  have hpath := continuous_eval.continuousAt.tendsto.comp ((hp.comp tendsto_fst).prodMk_nhds ht)
  have hcut : TendstoUniformly (fun z : ℕ × ClockInterval H => a z.1) q L := fun U hU =>
    tendsto_fst.eventually (ha U hU)
  have hamov := hcut.tendsto_comp q.continuous.continuousAt ht
  have hm := tendsto_allocatedTrim M hpath hamov (hz t)
    (fun z => hlo z.1 z.2) (fun z => hhi z.1 z.2)
  have hv := ((continuous_strictTrim M v q hz).tendsto t).comp ht
  exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hv f).prodMk_nhds
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm f)).mono_right (nhds_le_uniformity _)

/-- Uniform signed-test convergence for the unallocated strict trims. -/
theorem tendstoUniformly_integral_strictTrim (M : Model d) {H : ℝ}
    {p : ℕ → C(ClockInterval H, FiniteMeasure (Point d))}
    {v : C(ClockInterval H, FiniteMeasure (Point d))} (hp : Tendsto p atTop (𝓝 v))
    {a : ℕ → ClockInterval H → ℝ} {q : C(ClockInterval H, ℝ)}
    (ha : TendstoUniformly a q atTop)
    (hz : ∀ t, (v t : Measure _) {x | M.mass x = q t} = 0) (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun n t => ∫ x in {x | M.mass x < a n t}, f x ∂(p n t : Measure _))
      (fun t => ∫ x in {x | M.mass x < q t}, f x ∂(v t : Measure _)) atTop :=
  tendstoUniformly_integral_allocatedTrim M hp ha hz
    (τ := fun n t => (p n t).restrict {x | M.mass x < a n t}) (fun _ _ => le_rfl)
    (fun n t => Measure.restrict_mono_set _ (fun x (hx : M.mass x < a n t) => le_of_lt hx)) f

/-- The single-site correction in the empirical trim formula vanishes uniformly
when the limiting strict trim has mass one. The site may be the next deletion
and its location does not need to converge. -/
theorem tendstoUniformly_strictTrim_add_site (M : Model d) {H : ℝ}
    {p : ℕ → C(ClockInterval H, FiniteMeasure (Point d))}
    {v : C(ClockInterval H, FiniteMeasure (Point d))} (hp : Tendsto p atTop (𝓝 v))
    {a : ℕ → ClockInterval H → ℝ} {q : C(ClockInterval H, ℝ)}
    (ha : TendstoUniformly a q atTop)
    (hz : ∀ t, (v t : Measure _) {x | M.mass x = q t} = 0)
    (hunit : ∀ t, (v t {x | M.mass x < q t} : ℝ) = 1)
    (site : ℕ → ClockInterval H → Point d) (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun n t => (∫ x in {x | M.mass x < a n t}, f x ∂(p n t : Measure _)) +
      (1 - (p n t {x | M.mass x < a n t} : ℝ)) * f (site n t))
      (fun t => ∫ x in {x | M.mass x < q t}, f x ∂(v t : Measure _)) atTop := by
  have hm := tendstoUniformly_integral_strictTrim M hp ha hz (1 : Point d →ᵇ ℝ)
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, setIntegral_one_eq_measureReal,
    FiniteMeasure.measureReal_eq_coe_coeFn, hunit] at hm
  have hb : TendstoUniformly
      (fun n t => (1 - (p n t {x | M.mass x < a n t} : ℝ)) * f (site n t))
      (fun _ => 0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hden : 0 < ‖f‖+1 := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hm (ε/(‖f‖+1)) (div_pos hε hden)] with n hn
    intro t
    have hw := hn t
    rw [Real.dist_eq] at hw
    simp only [dist_zero_left, Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |1 - (p n t {x | M.mass x < a n t} : ℝ)| * (‖f‖+1) :=
        mul_le_mul_of_nonneg_left ((f.norm_coe_le_norm _).trans (by linarith)) (abs_nonneg _)
      _ < ε := (lt_div_iff₀ hden).mp hw
  simpa only [TendstoUniformly, Pi.add_apply, add_zero] using
    (tendstoUniformly_integral_strictTrim M hp ha hz f).add hb

end NestedSampling
