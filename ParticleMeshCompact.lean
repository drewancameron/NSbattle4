module

public import ParticleLateTransferLaw
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Joint transforms on a finite cube

Polynomials in real coordinates form a complex star algebra. Approximate
a continuous test uniformly, then pass to the two integrals with the same
sequence of approximations. No limiting measure is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

namespace Cube

private abbrev Box (m : ℕ) := Fin m → Set.Icc (0:ℝ) 1

variable {m : ℕ}

private def monomial (k : Fin m → ℕ) : C(Box m, ℂ) where
  toFun x := ∏ i, ((x i).val : ℂ) ^ k i
  continuous_toFun := by fun_prop

private theorem monomial_zero : monomial (m := m) 0 = 1 := by
  ext1 x
  simp [monomial]

private theorem monomial_mul (k l : Fin m → ℕ) :
    monomial k * monomial l = monomial (k + l) := by
  ext1 x
  simp only [ContinuousMap.mul_apply,monomial,ContinuousMap.coe_mk,Pi.add_apply,pow_add,
    Finset.prod_mul_distrib]

private theorem monomial_star (k : Fin m → ℕ) : star (monomial k) = monomial k := by
  ext1 x
  rw [ContinuousMap.star_apply]
  change starRingEnd ℂ (∏ i, ((x i).val : ℂ) ^ k i) = _
  simp [monomial]

private inductive Span : C(Box m, ℂ) → Prop
  | mono (k : Fin m → ℕ) : Span (monomial k)
  | add {f g} : Span f → Span g → Span (f+g)
  | scale (a : ℂ) {f} : Span f → Span (a • f)

private theorem Span.mul {f g : C(Box m, ℂ)} (hf : Span f) (hg : Span g) : Span (f*g) := by
  induction hf with
  | mono k =>
    induction hg with
    | mono l => rw [monomial_mul]; exact .mono _
    | add _ _ hi hj => rw [mul_add]; exact .add hi hj
    | scale a _ hi => rw [mul_smul_comm]; exact .scale a hi
  | add _ _ hi hj => rw [add_mul]; exact .add hi hj
  | scale a _ hi => rw [smul_mul_assoc]; exact .scale a hi

private theorem Span.conj {f : C(Box m, ℂ)} (hf : Span f) : Span (star f) := by
  induction hf with
  | mono k => rw [monomial_star]; exact .mono _
  | add _ _ hi hj => rw [star_add]; exact .add hi hj
  | scale a _ hi => rw [star_smul]; exact .scale _ hi

private def alg (m : ℕ) : StarSubalgebra ℂ C(Box m, ℂ) where
  carrier := {f | Span f}
  mul_mem' := fun h h' => Span.mul h h'
  add_mem' := fun h h' => Span.add h h'
  algebraMap_mem' a := by
    change Span _
    rw [Algebra.algebraMap_eq_smul_one, ← monomial_zero]
    exact .scale a (.mono _)
  star_mem' := fun h => Span.conj h

private theorem approx (f : C(Box m, ℂ)) :
    ∃ p : ℕ → C(Box m, ℂ), (∀ j, Span (p j)) ∧ Tendsto p atTop (𝓝 f) := by
  have hs : (alg m).toSubalgebra.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    let k : Fin m → ℕ := fun j => if i = j then 1 else 0
    have he (z : Box m) : monomial k z = ((z i).val : ℂ) := by
      simp [monomial,k]
    refine ⟨monomial k,⟨monomial k,Span.mono k,rfl⟩,?_⟩
    rw [he,he]
    exact fun h => hi (Subtype.ext (Complex.ofReal_injective h))
  refine (mem_closure_iff_seq_limit (s := (alg m : Set C(Box m, ℂ))) (a := f)).mp ?_
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
  exact Set.mem_univ f

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin m → Set.Icc (0:ℝ) 1} {Y : Ω → ℂ}

private theorem int_test (hx : Measurable X) (f : C(Box m, ℂ)) :
    Integrable (fun ω => f (X ω)) μ :=
  .of_bound (f.continuous.measurable.comp hx).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun ω => f.norm_coe_le_norm (X ω))

private theorem int_weight (hx : Measurable X) (hy : Measurable Y) (by' : ∀ ω, ‖Y ω‖ ≤ 1)
    (f : C(Box m, ℂ)) : Integrable (fun ω => f (X ω) * Y ω) μ :=
  (int_test hx f).mul_bdd hy.aestronglyMeasurable (ae_of_all _ by')

private theorem int_dist (hx : Measurable X) (hy : Measurable Y) (by' : ∀ ω, ‖Y ω‖ ≤ 1)
    (f g : C(Box m, ℂ)) :
    dist (∫ ω, f (X ω) * Y ω ∂μ) (∫ ω, g (X ω) * Y ω ∂μ) ≤ dist f g := by
  rw [dist_eq_norm,← integral_sub (int_weight hx hy by' f) (int_weight hx hy by' g)]
  have hb (ω) : ‖f (X ω) * Y ω - g (X ω) * Y ω‖ ≤ dist f g := by
    rw [← sub_mul,norm_mul,← dist_eq_norm]
    exact (mul_le_of_le_one_right dist_nonneg (by' ω)).trans
      (ContinuousMap.dist_apply_le_dist _)
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)

end

end Cube

open Cube in
/-- Mixed moments with a bounded complex multiplier determine the same
factorization for every continuous function on the closed cube. -/
theorem mesh_compact {d : ℕ} (D : SamplerData d) {m : ℕ}
    (X : ∀ n, Noise D n → Fin m → Set.Icc (0:ℝ) 1) (hm : ∀ n, Measurable (X n))
    (Y : ∀ n, Noise D n → ℂ) (hy : ∀ n, Measurable (Y n)) (by' : ∀ n ω, ‖Y n ω‖ ≤ 1)
    (v : ℂ) (_hv : ‖v‖ ≤ 1)
    (h : ∀ k : Fin m → ℕ, ∃ c : ℂ,
      Tendsto (fun n => ∫ ω, ∏ i, (((X n ω i).val : ℂ) ^ k i) ∂runLaw D n) atTop (𝓝 c) ∧
      Tendsto (fun n => ∫ ω, (∏ i, (((X n ω i).val : ℂ) ^ k i)) * Y n ω ∂runLaw D n)
        atTop (𝓝 (c*v)))
    (f : (Fin m → Set.Icc (0:ℝ) 1) → ℂ) (hf : Continuous f) :
    ∃ c : ℂ, Tendsto (fun n => ∫ ω, f (X n ω) ∂runLaw D n) atTop (𝓝 c) ∧
      Tendsto (fun n => ∫ ω, f (X n ω) * Y n ω ∂runLaw D n) atTop (𝓝 (c*v)) := by
  let U (g : C(Box m, ℂ)) n := ∫ ω, g (X n ω) ∂runLaw D n
  let V (g : C(Box m, ℂ)) n := ∫ ω, g (X n ω) * Y n ω ∂runLaw D n
  have hs (g : C(Box m, ℂ)) (hg : Span g) :
      ∃ c : ℂ, Tendsto (U g) atTop (𝓝 c) ∧ Tendsto (V g) atTop (𝓝 (c*v)) := by
    induction hg with
    | mono k => exact h k
    | @add g g' _ _ hi hj =>
      obtain ⟨a,ha,ha'⟩ := hi
      obtain ⟨b,hb,hb'⟩ := hj
      refine ⟨a+b,(ha.add hb).congr (fun n => ?_),?_⟩
      · simp only [U,ContinuousMap.add_apply]
        exact (integral_add (int_test (μ := runLaw D n) (hm n) g) (int_test (μ := runLaw D n) (hm n) g')).symm
      rw [add_mul]
      refine (ha'.add hb').congr (fun n => ?_)
      simp only [V,ContinuousMap.add_apply,add_mul]
      exact (integral_add (int_weight (μ := runLaw D n) (hm n) (hy n) (by' n) g)
        (int_weight (μ := runLaw D n) (hm n) (hy n) (by' n) g')).symm
    | @scale a g _ hi =>
      obtain ⟨b,hb,hb'⟩ := hi
      refine ⟨a*b,(hb.const_mul a).congr (fun n => ?_),?_⟩
      · simp only [U,ContinuousMap.smul_apply,smul_eq_mul,integral_const_mul]
      rw [mul_assoc]
      refine (hb'.const_mul a).congr (fun n => ?_)
      simp only [V,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  let F : C(Box m, ℂ) := ⟨f,hf⟩
  obtain ⟨p,hp,hpf⟩ := approx F
  choose a ha hb using fun j => hs _ (hp j)
  obtain ⟨c,hc,hac⟩ := late_limits (X := U F) ha (fun ε hε => by
    filter_upwards [Metric.tendsto_nhds.mp hpf ε hε] with j hj
    refine Eventually.of_forall fun n => ?_
    have he := int_dist (μ := runLaw D n) (hm n) (measurable_const (a := (1:ℂ)))
      (fun _ => (norm_one (α := ℂ)).le) F (p j)
    rw [dist_comm] at hj
    simpa only [U,mul_one] using he.trans hj.le)
  refine ⟨c,hc,late_limit (X := V F) hb (hac.mul_const v) ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hpf ε hε] with j hj
  rw [dist_comm] at hj
  exact Eventually.of_forall fun n => (int_dist (μ := runLaw D n) (hm n) (hy n) (by' n) F (p j)).trans hj.le

end ParticleReview.Shrinking
