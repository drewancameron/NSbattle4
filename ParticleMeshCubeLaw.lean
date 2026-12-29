module

public import ParticleMeshCompact
import all ParticleMeshCompact
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # A probability law determined by the grid moments

Compactness gives a candidate probability without imposing a distribution
outside the cube. The joint transform theorem supplies convergence of every
continuous test. Equality of all monomial integrals determines these limits.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ}

open Cube in
theorem mesh_cube_law (D : SamplerData d)
    (X : ∀ n, Noise D n → Fin m → Set.Icc (0:ℝ) 1) (hm : ∀ n, Measurable (X n))
    (c : (Fin m → ℕ) → ℂ) (h : ∀ k : Fin m → ℕ,
      Tendsto (fun n => ∫ ω, ∏ i, (((X n ω i).val : ℂ) ^ k i) ∂runLaw D n) atTop (𝓝 (c k))) :
    ∃ ν : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1),
      (∀ k : Fin m → ℕ, (∫ y : Fin m → Set.Icc (0:ℝ) 1, ∏ i, (((y i).val : ℂ) ^ k i) ∂(ν : Measure _)) = c k) ∧
      (∀ f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ, Continuous f →
        Tendsto (fun n => ∫ ω, f (X n ω) ∂runLaw D n) atTop (𝓝 (∫ y, f y ∂(ν : Measure _)))) := by
  let P : ℕ → ProbabilityMeasure (Box m) := fun n =>
    ⟨(runLaw D n).map (X n),(Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance⟩
  obtain ⟨ν,s,hs,hlim⟩ := CompactSpace.tendsto_subseq P
  have hu (f : C(Box m, ℂ)) :
      Tendsto (fun i => ∫ ω, f (X (s i) ω) ∂runLaw D (s i)) atTop
        (𝓝 (∫ y, f y ∂(ν : Measure _))) := by
    have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim
      (BoundedContinuousFunction.mkOfCompact f)
    refine hh.congr fun i => ?_
    exact integral_map (hm (s i)).aemeasurable f.continuous.measurable.aestronglyMeasurable
  refine ⟨ν,fun k => tendsto_nhds_unique (hu (monomial k)) ((h k).comp hs.tendsto_atTop),?_⟩
  intro f hf
  obtain ⟨a,ha,_⟩ := mesh_compact D X hm (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => (norm_one (α := ℂ)).le) 1 (norm_one (α := ℂ)).le
      (fun k => ⟨c k,h k,by simpa only [mul_one] using h k⟩) f hf
  have he : a = ∫ y, f y ∂(ν : Measure _) :=
    tendsto_nhds_unique (ha.comp hs.tendsto_atTop) (hu ⟨f,hf⟩)
  rwa [← he]

open Cube in
/-- Grid moments determine every complex continuous integral on the cube,
including for laws with mass on a face. -/
theorem mesh_cube_unique (ν μ : ProbabilityMeasure (Fin m → Set.Icc (0:ℝ) 1))
    (h : ∀ k : Fin m → ℕ, (∫ y : Fin m → Set.Icc (0:ℝ) 1, ∏ i, (((y i).val : ℂ) ^ k i) ∂(ν : Measure _)) =
      (∫ y : Fin m → Set.Icc (0:ℝ) 1, ∏ i, (((y i).val : ℂ) ^ k i) ∂(μ : Measure _)))
    (f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ) (hf : Continuous f) :
    (∫ y, f y ∂(ν : Measure _)) = (∫ y, f y ∂(μ : Measure _)) := by
  let U (ρ : ProbabilityMeasure (Box m)) (g : C(Box m, ℂ)) := ∫ y, g y ∂(ρ : Measure (Box m))
  have hadd (ρ : ProbabilityMeasure (Box m)) (g g' : C(Box m, ℂ)) :
      U ρ (g + g') = U ρ g + U ρ g' := by
    exact integral_add (int_test (μ := (ρ : Measure (Box m))) measurable_id g)
      (int_test (μ := (ρ : Measure (Box m))) measurable_id g')
  have he (g : C(Box m, ℂ)) (hg : Span g) : U ν g = U μ g := by
    induction hg with
    | mono k => exact h k
    | add _ _ hi hj => rw [hadd,hadd,hi,hj]
    | scale a _ hi =>
      simpa only [U,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul] using
        congrArg (a * ·) hi
  let F : C(Box m, ℂ) := ⟨f,hf⟩
  obtain ⟨p,hp,hpf⟩ := approx F
  have ht (ρ : ProbabilityMeasure (Box m)) :
      Tendsto (fun j => U ρ (p j)) atTop (𝓝 (U ρ F)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hpf ε hε] with j hj
    have hb := int_dist (μ := (ρ : Measure (Box m))) measurable_id (measurable_const (a := (1:ℂ)))
      (fun _ => (norm_one (α := ℂ)).le) (p j) F
    simpa only [U,id_eq,mul_one] using hb.trans_lt hj
  exact tendsto_nhds_unique ((ht ν).congr fun j => he _ (hp j)) (ht μ)

end ParticleReview.Shrinking
