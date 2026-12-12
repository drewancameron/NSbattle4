module

public import LiveTrimLimit
public import BirthMartingale
public import MetropolisBirth
public import KernelContinuity
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba

/-! # Survivor predictions along convergent physical records -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- Weak convergence of seed laws allows a jointly continuous bounded test
to vary with a converging cutoff. -/
theorem tendsto_integral_varying_cutoff {ι : Type*} {l : Filter ι}
    {a : ι → ℝ} {b : ℝ} (ha : Tendsto a l (𝓝 b))
    {μ : ι → ProbabilityMeasure (Point d)} {ν : ProbabilityMeasure (Point d)}
    (hμ : Tendsto μ l (𝓝 ν)) (g : (ℝ × Point d) →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, g (a i, x) ∂(μ i : Measure _)) l
      (𝓝 (∫ x, g (b, x) ∂(ν : Measure _))) := by
  have hp := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((continuous_diracProba.continuousAt.tendsto.comp ha).prodMk_nhds hμ)
  have he (r : ℝ) (η : ProbabilityMeasure (Point d)) :
      ∫ x, g x ∂((diracProba r).prod η : Measure _) = ∫ x, g (r, x) ∂(η : Measure _) := by
    rw [ProbabilityMeasure.toMeasure_prod, integral_prod _ (g.integrable (μ := ((diracProba r : ProbabilityMeasure ℝ) : Measure ℝ).prod (η : Measure _)))]
    simp [diracProba]
  simpa only [Function.comp_apply, he] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp g)

/-- The empirical probability law of the completed live labels. -/
def liveProbability (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ) :
    ProbabilityMeasure (Point d) :=
  ProbabilityMeasure.map (⟨uniformFinite (Label n), inferInstance⟩ : ProbabilityMeasure (Label n))
    (live D n ω k)

theorem integral_liveProbability (D : SamplerData d) (n : ℕ) (ω : Noise D n)
    (k : ℕ) (f : Point d → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂(liveProbability D n ω k : Measure _) = liveMean D n ω k f := by
  change ∫ x, f x ∂(uniformFinite (Label n)).map (live D n ω k) = _
  rw [integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable,
    integral_fintype (Integrable.of_finite (f := fun i => f (live D n ω k i)))]
  simp [measureReal_def, uniformFinite, liveMean, Label, smul_eq_mul, div_eq_inv_mul,
    Finset.mul_sum, ENNReal.toReal_add]

/-- A strict sublevel restriction with unit mass, as a probability law. -/
def strictTrimProbability (M : Model d) (v : FiniteMeasure (Point d)) (q : ℝ)
    (hu : (v : Measure _).real {x | M.mass x < q} = 1) : ProbabilityMeasure (Point d) :=
  ⟨(v : Measure _).restrict {x | M.mass x < q}, ⟨by
    rw [Measure.restrict_apply_univ, ← ofReal_measureReal, hu, ENNReal.ofReal_one]⟩⟩

/-- The limiting strict trim varies weakly continuously on a diffuse unit quantile. -/
theorem continuous_strictTrimProbability (M : Model d) {H : ℝ}
    (v : C(ClockInterval H, FiniteMeasure (Point d))) (q : C(ClockInterval H, ℝ))
    (hz : ∀ t, (v t : Measure _) {x | M.mass x = q t} = 0)
    (hu : ∀ t, (v t : Measure _).real {x | M.mass x < q t} = 1) :
    Continuous (fun t => strictTrimProbability M (v t) (q t) (hu t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    ((continuous_strictTrim M v q hz).tendsto t) f

/-- Along physical record paths the live empirical measure converges weakly at
every varying observation time tending to a fixed time on the horizon. -/
theorem tendsto_liveProbability_of_recordPath (M : Model d) {H : ℝ} (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) (ω : ∀ j, Noise M.toSamplerData (row j))
    {v : C(ClockInterval H, FiniteMeasure (Point d))}
    {q : C(ClockInterval H, Icc (0 : ℝ) 1)}
    (hp : Tendsto (fun j => recordMeasurePath M (row j) (ω j) H) atTop (𝓝 v))
    (hdom : ∀ t, M.prior ≤ (v t : Measure (Point d)))
    (hz : ∀ t (a : Icc (0 : ℝ) 1), (v t : Measure (Point d)) {x | M.mass x = a} = 0)
    (hunit : ∀ t, (v t : Measure (Point d)).real {x | M.mass x < q t} = 1)
    (hinj : ∀ j k, InjOn M.mass (recordedSites M.toSamplerData (row j) (ω j) k))
    {ι : Type*} {L : Filter ι} {j : ι → ℕ} {s : ι → ClockInterval H} {t : ClockInterval H}
    (hj : Tendsto j L atTop) (ht : Tendsto s L (𝓝 t)) :
    Tendsto (fun i => liveProbability M.toSamplerData (row (j i)) (ω (j i))
      (completed (row (j i)) (s i))) L (𝓝 (strictTrimProbability M (v t) (q t) (hunit t))) := by
  let level : C(ClockInterval H, ℝ) := ⟨fun u => q u, continuous_subtype_val.comp q.continuous⟩
  have hν := continuous_strictTrimProbability M v level (fun u => hz u (q u)) hunit
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf := tendstoUniformly_liveMean_of_diffuse_recordPath M row hr ω hp hdom hz hunit hinj f
  have hh : TendstoUniformly (fun i (u : ClockInterval H) =>
      liveMean M.toSamplerData (row (j i)) (ω (j i)) (completed (row (j i)) u) f)
      (fun u => ∫ x in {x | M.mass x < q u}, f x ∂(v u : Measure _)) L :=
    fun U hU => hj.eventually (hf U hU)
  have hlim : ContinuousAt (fun u => ∫ x in {x | M.mass x < q u}, f x ∂(v u : Measure _)) t :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hν.tendsto t) f
  simpa only [integral_liveProbability _ _ _ _ _ f.continuous.measurable,
    strictTrimProbability, ProbabilityMeasure.coe_mk] using hh.tendsto_comp hlim ht

/-- Along converging physical record paths, the empirical live mean allows
bounded jointly continuous tests of both current mass and seed position. -/
theorem tendstoUniformly_liveMean_varying_cutoff (M : Model d) {H : ℝ} (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) (ω : ∀ j, Noise M.toSamplerData (row j))
    {v : C(ClockInterval H, FiniteMeasure (Point d))}
    {q : C(ClockInterval H, Icc (0 : ℝ) 1)}
    (hp : Tendsto (fun j => recordMeasurePath M (row j) (ω j) H) atTop (𝓝 v))
    (hdom : ∀ t, M.prior ≤ (v t : Measure (Point d)))
    (hz : ∀ t (a : Icc (0 : ℝ) 1), (v t : Measure (Point d)) {x | M.mass x = a} = 0)
    (hunit : ∀ t, (v t : Measure (Point d)).real {x | M.mass x < q t} = 1)
    (hinj : ∀ j k, InjOn M.mass (recordedSites M.toSamplerData (row j) (ω j) k))
    (g : (ℝ × Point d) →ᵇ ℝ) :
    TendstoUniformly (fun j (t : ClockInterval H) =>
      let k := completed (row j) t
      liveMean M.toSamplerData (row j) (ω j) k (fun x => g (currentMass M (row j) (ω j) k, x)))
      (fun t => ∫ x in {x | M.mass x < q t}, g (q t, x) ∂(v t : Measure _)) atTop := by
  let μ := fun j (s : ClockInterval H) => liveProbability M.toSamplerData (row j) (ω j)
    (completed (row j) s)
  let ν := fun s => strictTrimProbability M (v s) (q s) (hunit s)
  let a := fun j (s : ClockInterval H) => currentMass M (row j) (ω j) (completed (row j) s)
  let level : C(ClockInterval H, ℝ) := ⟨fun s => q s, continuous_subtype_val.comp q.continuous⟩
  have hc := (tendstoUniformly_currentMass_and_level_atoms M row ω hp hdom hz hunit).1
  have hν : Continuous ν := continuous_strictTrimProbability M v level (fun u => hz u (q u)) hunit
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
  have ht : Tendsto (fun z : ℕ × ClockInterval H => z.2) L (𝓝 t) := tendsto_snd
  have hm : Tendsto (fun z : ℕ × ClockInterval H => μ z.1 z.2) L (𝓝 (ν t)) :=
    tendsto_liveProbability_of_recordPath M row hr ω hp hdom hz hunit hinj tendsto_fst ht
  have hac : TendstoUniformly (fun z : ℕ × ClockInterval H => a z.1) level L :=
    fun U hU => tendsto_fst.eventually (hc U hU)
  have h₁ := tendsto_integral_varying_cutoff (hac.tendsto_comp level.continuous.continuousAt ht) hm g
  have h₂ := tendsto_integral_varying_cutoff ((level.continuous.tendsto t).comp ht)
    ((hν.tendsto t).comp ht) g
  have hh := (h₂.prodMk_nhds h₁).mono_right (nhds_le_uniformity _)
  have he (j : ℕ) (s : ClockInterval H) :
      ∫ x, g (a j s, x) ∂(μ j s : Measure _) =
        liveMean M.toSamplerData (row j) (ω j) (completed (row j) s) (fun x => g (a j s, x)) :=
    integral_liveProbability _ _ _ _ _ (g.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  change Tendsto (fun z : ℕ × ClockInterval H =>
    (∫ x, g (level z.2, x) ∂(ν z.2 : Measure _), ∫ x, g (a z.1 z.2, x) ∂(μ z.1 z.2 : Measure _))) L (uniformity ℝ) at hh
  simpa only [Function.comp_apply, he, ν, strictTrimProbability, ProbabilityMeasure.coe_mk,
    level, ContinuousMap.coe_mk, a] using hh

/-- At event k+1 the survivor prediction differs from testing all N live
labels against the replacement operator at the current cutoff by at most 2‖f‖/N. -/
theorem abs_survivorBirthMean_sub_liveReplacement (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d →ᵇ ℝ) :
    |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f -
      liveMean M.toSamplerData n ω k (replacementTest M (currentMass M n ω k) f)| ≤
        2 * ‖f‖ / population n := by
  let z := deleted M.toSamplerData n ω (k+1)
  let g := replacementTest M (currentMass M n ω k) f
  let S := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f
  let m := liveMean M.toSamplerData n ω k g
  have hq : M.mass z = currentMass M n ω k :=
    ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω k
  have hwalk : walkTest M.toSamplerData (M.likelihood z) f = g := by
    funext x
    rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt z f f.continuous.measurable
      f.norm_coe_le_norm, hq]
  have hS := survivorBirthMean_eq_liveMean_sub_deleted M.toSamplerData n ω k f
  change S = (population n * liveMean M.toSamplerData n ω k
    (walkTest M.toSamplerData (M.likelihood z) f) - walkTest M.toSamplerData (M.likelihood z) f z) /
    (n+1 : ℝ) at hS
  rw [hwalk] at hS
  have hn := (eq_div_iff (by positivity : (n+1 : ℝ) ≠ 0)).mp hS
  have he : (S - m) * population n = S - g z := by
    dsimp only [population, m] at hn ⊢
    linarith only [hn]
  have hb := abs_survivorBirthMean_le M.toSamplerData (live M.toSamplerData n ω k)
    (ω.2 k).1 f f.norm_coe_le_norm
  have hg : |g z| ≤ ‖f‖ := abs_iterate_attemptTest_le M _ _ f.norm_coe_le_norm z
  have hN : 0 < population n := by unfold population; positivity
  change |S-m| ≤ _
  rw [le_div_iff₀ hN, ← abs_of_pos hN, ← abs_mul, he]
  exact (abs_sub _ _).trans (by change |S| + |g z| ≤ _; linarith)

/-- The conditional mean of the next actual birth converges uniformly to
the limiting live trim tested against the finite-step replacement kernel. -/
theorem tendstoUniformly_survivorBirthMean_of_recordPath (M : Model d) {H : ℝ} (row : ℕ → ℕ)
    (hr : Tendsto row atTop atTop) (ω : ∀ j, Noise M.toSamplerData (row j))
    {v : C(ClockInterval H, FiniteMeasure (Point d))}
    {q : C(ClockInterval H, Icc (0 : ℝ) 1)}
    (hp : Tendsto (fun j => recordMeasurePath M (row j) (ω j) H) atTop (𝓝 v))
    (hdom : ∀ t, M.prior ≤ (v t : Measure (Point d)))
    (hz : ∀ t (a : Icc (0 : ℝ) 1), (v t : Measure (Point d)) {x | M.mass x = a} = 0)
    (hunit : ∀ t, (v t : Measure (Point d)).real {x | M.mass x < q t} = 1)
    (hinj : ∀ j k, InjOn M.mass (recordedSites M.toSamplerData (row j) (ω j) k))
    (f : Point d →ᵇ ℝ) :
    TendstoUniformly (fun j (t : ClockInterval H) =>
      let k := completed (row j) t
      survivorBirthMean M.toSamplerData (live M.toSamplerData (row j) (ω j) k) ((ω j).2 k).1 f)
      (fun t => ∫ x in {x | M.mass x < q t}, replacementTest M (q t) f x ∂(v t : Measure _))
      atTop := by
  have hl := tendstoUniformly_liveMean_varying_cutoff M row hr ω hp hdom hz hunit hinj
    (replacementJointTest M f)
  have hsmall : Tendsto (fun j => 2 * ‖f‖ / population (row j)) atTop (𝓝 0) :=
    (Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _).comp hr
  rw [Metric.tendstoUniformly_iff] at hl ⊢
  intro ε hε
  filter_upwards [hl (ε/2) (half_pos hε), hsmall.eventually_lt_const (half_pos hε)] with j hj hs
  intro t
  have hb := abs_survivorBirthMean_sub_liveReplacement M (row j) (ω j) (completed (row j) t) f
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hj t)
    (show dist _ (survivorBirthMean _ _ _ _) < ε/2 from
      by rw [Real.dist_eq, abs_sub_comm]; exact hb.trans_lt hs)).trans_eq (add_halves ε))

end NestedSampling
