module

public import J1FiniteClocks
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Borel paths with finitely many strict crossings (Borel assertion after G5.24)

Record the weak order of the crossing times and all endpoint incidences
as discrete data. On each such stratum a single clock change aligns the
strict indicators, even for simultaneous jumps in different coordinates.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling

variable {H : ℝ} {ι : Type*} [Fintype ι] {κ Ω : Type*} [Fintype κ]

private theorem uniform_clock_comp {p : ℕ → C(ClockInterval H, ι → ℝ)}
    {q : C(ClockInterval H, ι → ℝ)} (hp : Tendsto p atTop (𝓝 q))
    {σ : ℕ → (ClockInterval H ≃o ClockInterval H)}
    (hσ : TendstoUniformly (fun n t => ((σ n t : ClockInterval H) : ℝ))
      (fun t => (t : ℝ)) atTop) :
    TendstoUniformly (fun n t => p n (σ n t)) q atTop := by
  have htime : TendstoUniformly (fun n t => σ n t) id atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε => Metric.tendstoUniformly_iff.mp hσ ε hε
  have hq := (CompactSpace.uniformContinuous_of_continuous q.continuous).comp_tendstoUniformly htime
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hp
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hq _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hp _ (half_pos hε)] with n hn hm t
  exact lt_of_le_of_lt (dist_triangle _ (q (σ n t)) _)
    ((add_lt_add (hn t) (hm (σ n t))).trans_eq (add_halves ε))

omit [Fintype ι] in
private theorem measurable_via_discrete_data [m : MeasurableSpace Ω]
    {E F : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [DiscreteTopology F] [Finite F]
    [MeasurableSpace F] [BorelSpace F]
    (X : Ω → DPath H (ι)) (f : Ω → E) (g : Ω → F)
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ (s : ℕ → Ω) (x : Ω), Tendsto (f ∘ s) atTop (𝓝 (f x)) →
      (∀ n, g (s n) = g x) → J1Sequence (X ∘ s) (X x)) : Measurable X := by
  classical
  let p := fun x => (f x, g x)
  let := TopologicalSpace.induced p inferInstance
  have hi : Topology.IsInducing p := ⟨rfl⟩
  have := hi.firstCountableTopology
  have : OpensMeasurableSpace Ω := by
    constructor
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact (hf.prodMk hg).comap_le
  apply Continuous.measurable
  rw [continuous_iff_seqContinuous]
  intro s x hs
  have hp := hi.tendsto_nhds_iff.mp hs
  have he : ∀ᶠ n in atTop, g (s n) = g x :=
    (show Tendsto (fun n => g (s n)) atTop (𝓝 (g x)) from hp.snd_nhds).eventually
      ((isOpen_discrete ({g x} : Set F)).eventually_mem (mem_singleton _))
  let v := fun n => if g (s n) = g x then s n else x
  have hv : s =ᶠ[atTop] v := he.mono fun n hn => (ite_eq_left hn).symm
  have hv' : ∀ n, g (v n) = g x := by
    intro n
    simp only [v]
    split <;> first | assumption | rfl
  exact (h v x (hp.fst_nhds.congr' (hv.fun_comp f)) hv').tendsto.congr' (hv.symm.fun_comp X)

/-- A finite sum of continuous paths with measurable strict crossing
times is Borel for the challenge's vector J1 topology. Terms which stay
active through H belong in the continuous part c. -/
theorem measurable_finiteJumpPath [MeasurableSpace Ω] (hH : 0 ≤ H)
    (X : Ω → DPath H (ι)) (c : Ω → C(ClockInterval H, ι → ℝ))
    (b : κ → Ω → C(ClockInterval H, ι → ℝ)) (u : κ → Ω → ClockInterval H)
    (hc : Measurable c) (hb : ∀ j, Measurable (b j)) (hu : ∀ j, Measurable (u j))
    (hX : ∀ ω t, (X ω).val t = c ω t + ∑ j, if t < u j ω then b j ω t else 0) :
    Measurable X := by
  classical
  let f := fun ω => (c ω, (fun j => b j ω), (fun j => u j ω))
  let g := fun ω => ((fun i j => if u i ω ≤ u j ω then true else false),
    (fun i => if (u i ω : ℝ) = 0 then true else false),
    (fun i => if (u i ω : ℝ) = H then true else false))
  have hf : Measurable f :=
    hc.prodMk ((Measurable.of_eval hb).prodMk (Measurable.of_eval hu))
  have hg : Measurable g := by
    refine Measurable.prodMk (Measurable.of_eval fun i =>
      Measurable.of_eval fun j => Measurable.ite (measurableSet_le (hu i) (hu j))
        measurable_const measurable_const) ?_
    exact Measurable.prodMk
      (Measurable.of_eval fun i => Measurable.ite
        (measurableSet_eq_fun (hu i).subtype_val measurable_const) measurable_const measurable_const)
      (Measurable.of_eval fun i => Measurable.ite
        (measurableSet_eq_fun (hu i).subtype_val measurable_const) measurable_const measurable_const)
  apply measurable_via_discrete_data X f g hf hg
  intro s x hs he
  obtain ⟨σ, hσ, hmatch⟩ := exists_matching_clocks hH (fun i => u i x)
    (fun n i => u i (s n)) (fun i => tendsto_pi_nhds.mp hs.snd_nhds.snd_nhds i)
    (fun n i j => by simpa [g] using congrArg (fun z => z.1 i j) (he n).symm)
    (fun n i => by simpa [g] using congrArg (fun z => z.2.1 i) (he n).symm)
    (fun n i => by simpa [g] using congrArg (fun z => z.2.2 i) (he n).symm)
  refine ⟨σ, hσ, ?_⟩
  have hterm (i : κ) : TendstoUniformly
      (fun n t => if σ n t < u i (s n) then b i (s n) (σ n t) else 0)
      (fun t => if t < u i x then b i x t else 0) atTop := by
    have hpath := uniform_clock_comp (tendsto_pi_nhds.mp hs.snd_nhds.fst_nhds i) hσ
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hpath ε hε] with n hn t
    simp only [← hmatch n i, OrderIso.lt_iff_lt]
    split
    · exact hn t
    · simpa using hε
  have hsum (S : Finset κ) : TendstoUniformly
      (fun n t => ∑ i ∈ S, if σ n t < u i (s n) then b i (s n) (σ n t) else 0)
      (fun t => ∑ i ∈ S, if t < u i x then b i x t else 0) atTop := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (tendsto_const_nhds (x := (0 : ι → ℝ))).tendstoUniformly_const
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  rw [show (X x).val = _ from funext (hX x)]
  simp only [Function.comp_apply, hX]
  exact (uniform_clock_comp hs.fst_nhds hσ).add (hsum Finset.univ)

end NestedSampling
