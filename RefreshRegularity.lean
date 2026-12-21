module

public import RefreshOperator
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Borel regularity and approximation from below for ordered refreshment moves -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ} {A : Type*} [MeasurableSpace A]

/-- The cut and the test may depend on the same measurable parameter. -/
theorem measurable_refreshStep_param (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] {a : A → ℝ} (ha : Measurable a)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => refreshStep M R (a p.1) (f p.1) p.2) := by
  let κ : Kernel (A × Point d) (Point d) := R.comap (Prod.snd : A × Point d → Point d) measurable_snd
  have h : Measurable (fun q : (A × Point d) × Point d =>
      if M.mass q.2 < a q.1.1 then f q.1.1 q.2 else f q.1.1 q.1.2) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd)
      (ha.comp (measurable_fst.comp measurable_fst)))
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hf.comp measurable_fst)
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem measurable_refreshStep (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (refreshStep M R a f) :=
  (measurable_refreshStep_param M R (a := fun _ : Unit => a) measurable_const
    (f := fun _ => f) (hf.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)

theorem abs_refreshStep_le (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (a : ℝ) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (x : Point d) : |refreshStep M R a f x| ≤ B := by
  have h (y : Point d) : ‖if M.mass y < a then f y else f x‖ ≤ B := by
    split <;> exact hb _
  simpa [refreshStep] using norm_integral_le_of_norm_le_const (μ := R x)
    (f := fun y => if M.mass y < a then f y else f x) (ae_of_all _ h)

theorem measurable_refreshProduct_param (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {a : A → ℝ} (ha : Measurable a)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => refreshProduct M Rs (a p.1) (f p.1) p.2) := by
  induction Rs with
  | nil => exact hf
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    exact measurable_refreshStep_param M R ha
      (f := fun z => refreshProduct M Rs (a z) (f z)) (ih hRs)

theorem measurable_refreshProduct (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (refreshProduct M Rs a f) :=
  (measurable_refreshProduct_param M Rs hRs (a := fun _ : Unit => a) measurable_const
    (f := fun _ => f) (hf.comp measurable_snd)).comp
      ((measurable_const (a := ())).prodMk measurable_id)

theorem abs_refreshProduct_le (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (a : ℝ) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (x : Point d) : |refreshProduct M Rs a f x| ≤ B := by
  induction Rs generalizing x with
  | nil => exact hb x
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    exact abs_refreshStep_le M R a (ih hRs) x

/-- At equality a destination is rejected for every approximating cut and for the
limit cut. This works even if the entire transition law lies on the shell. -/
theorem tendsto_refreshStep_from_below (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] {a : ℕ → ℝ} {v : ℝ} (ha : ∀ j, a j ≤ v) (ht : Tendsto a atTop (𝓝 v))
    {g : ℕ → Point d → ℝ} {f : Point d → ℝ} (hg : ∀ j, Measurable (g j))
    {B : ℝ} (hb : ∀ j x, |g j x| ≤ B)
    (hlim : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x))) (x : Point d) :
    Tendsto (fun j => refreshStep M R (a j) (g j) x) atTop (𝓝 (refreshStep M R v f x)) := by
  unfold refreshStep
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro j
    exact (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      (hg j) measurable_const).aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all _ fun y => by split <;> exact hb j _
  · refine ae_of_all _ fun y => ?_
    by_cases h : M.mass y < v
    · rw [ite_eq_left h]
      apply (hlim y).congr'
      filter_upwards [ht.eventually_const_lt h] with j hj
      rw [ite_eq_left hj]
    · rw [ite_eq_right h]
      apply (hlim x).congr'
      exact Eventually.of_forall fun j => (ite_eq_right (not_lt.mpr ((ha j).trans (le_of_not_gt h)))).symm

/-- Pointwise passage through any finite ordered product at each physical seed.
No commutation, reversibility or spatial density is required. -/
theorem tendsto_refreshProduct_from_below (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {a : ℕ → ℝ} {v : ℝ} (ha : ∀ j, a j ≤ v)
    (ht : Tendsto a atTop (𝓝 v)) {g : ℕ → Point d → ℝ} {f : Point d → ℝ}
    (hg : ∀ j, Measurable (g j)) {B : ℝ} (hb : ∀ j x, |g j x| ≤ B)
    (hlim : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x))) (x : Point d) :
    Tendsto (fun j => refreshProduct M Rs (a j) (g j) x) atTop
      (𝓝 (refreshProduct M Rs v f x)) := by
  induction Rs generalizing x with
  | nil => exact hlim x
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    exact tendsto_refreshStep_from_below M R ha ht
      (fun j => measurable_refreshProduct M Rs hRs (a j) (hg j))
      (fun j => abs_refreshProduct_le M Rs hRs (a j) (hb j)) (ih hRs) x

end NestedSampling
