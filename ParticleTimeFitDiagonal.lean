module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Continuity and uniform approximation of a limiting fit

Assume every convergent sequence of parameters gives convergence on the
corresponding rows, with the limit depending only on the parameter limit.
Passing to strictly increasing rows and filling the missing parameters
gives convergence on the product filter. No continuity of an individual
row is required. The result applies to metric parameter spaces and to
pseudometric outputs.
-/

@[expose] public section
open Filter Set Topology
namespace ParticleReview.Shrinking
variable {A B : Type*} [TopologicalSpace A] [FirstCountableTopology A] [UniformSpace B]
  (F : ℕ → A → B) (f : A → B)
  (h : ∀ (a : ℕ → A) (x : A), Tendsto a atTop (𝓝 x) →
    Tendsto (fun n => F n (a n)) atTop (𝓝 (f x)))

include h

omit [FirstCountableTopology A] in
/-- Missing rows may be given the limiting parameter. -/
theorem time_fit_subseq {j : ℕ → ℕ} (hj : StrictMono j) {a : ℕ → A} {x : A}
    (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun k => F (j k) (a k)) atTop (𝓝 (f x)) := by
  let b := Function.extend j a (fun _ => x)
  have hb : Tendsto b atTop (𝓝 x) := by
    intro U hU
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.eventually_mem hU)
    refine mem_atTop_sets.mpr ⟨j N,fun n hn => ?_⟩
    change b n ∈ U
    by_cases hn' : ∃ k, j k = n
    · obtain ⟨k,rfl⟩ := hn'
      rw [show b (j k) = a k from hj.injective.extend_apply _ _ _]
      exact hN k (hj.le_iff_le.mp hn)
    · rw [show b n = x from Function.extend_apply' _ _ _ hn']
      exact mem_of_mem_nhds hU
  exact ((h b x hb).comp hj.tendsto_atTop).congr fun k =>
    congrArg (F (j k)) (hj.injective.extend_apply a (fun _ => x) k)

/-- The row and the parameter can tend to their limits independently. -/
theorem time_fit_tendsto (x : A) :
    Tendsto (fun p : ℕ × A => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  refine tendsto_of_subseq_tendsto fun p hp => ?_
  obtain ⟨hj,ha⟩ := tendsto_prod_iff'.mp hp
  obtain ⟨φ,hφ,hjφ⟩ := strictMono_subseq_of_tendsto_atTop hj
  exact ⟨φ,time_fit_subseq F f h hjφ (ha.comp hφ.tendsto_atTop)⟩

/-- A closed neighbourhood of the fitted value contains all nearby row
values on a common tail. For each parameter there, take the row limit. -/
theorem time_fit_continuous : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x U hU => ?_
  obtain ⟨V,hV,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨I,hI,W,hW,hw⟩ := tendsto_prod_iff.mp (time_fit_tendsto F f h x) V hV
  change f ⁻¹' U ∈ 𝓝 x
  refine mem_of_superset hW fun y hy => hsub ?_
  exact hc.mem_of_tendsto (h (fun _ => y) y tendsto_const_nhds)
    (mem_of_superset hI fun n hn => hw n y hn hy)

/-- The row approximation converges locally uniformly in the parameter. -/
theorem time_fit_locally_uniform : TendstoLocallyUniformly F f atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
  have hlim := ((time_fit_continuous F f h).tendsto x).comp
    (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 x))
  exact (hlim.prodMk_nhds (time_fit_tendsto F f h x)).mono_right (nhds_le_uniformity _)

/-- One row threshold suffices on an arbitrary compact parameter set. -/
theorem time_fit_uniform (K : Set A) (hK : IsCompact K) :
    TendstoUniformlyOn F f atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (time_fit_locally_uniform F f h).tendstoLocallyUniformlyOn

end ParticleReview.Shrinking
