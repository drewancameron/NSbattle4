module

public import Challenge
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Disintegration of the prior on every fiber of a measurable encoding

A measurable right inverse supplies a valid lift even at exceptional target
states. This gives a transition that can start from every prescribed seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling

/-- The conditional lift has the prescribed joint law and projects back to
its input with probability one at every target state. -/
theorem exists_rankDisintegration {d : ℕ} {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (M : Model d) (f : Point d → E) (hf : Measurable f)
    (g : E → Point d) (hg : Measurable g) (hfg : Function.RightInverse g f) :
    ∃ D : Kernel E (Point d), IsMarkovKernel D ∧
      (M.prior.map f) ⊗ₘ D = M.prior.map (fun x => (f x, x)) ∧
      ∀ y, (D y).map f = Measure.dirac y := by
  classical
  let : Nonempty E := ⟨f 0⟩
  let K := condDistrib id f M.prior
  have hK : ∀ᵐ y ∂M.prior.map f, (K y).map f = Measure.dirac y := by
    filter_upwards [condDistrib_comp (μ := M.prior) hf.aemeasurable
      measurable_id.aemeasurable hf,
      condDistrib_comp_self (μ := M.prior) hf.aemeasurable measurable_id] with y hy hz
    rw [← Kernel.map_apply K hf y]
    exact hy.symm.trans hz
  obtain ⟨s, hsub, hs, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hK)
  let D := Kernel.piecewise hs (Kernel.deterministic g hg) K
  refine ⟨D, inferInstance, ?_, ?_⟩
  · have he : D =ᵐ[M.prior.map f] K := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
      exact ite_eq_right hy
    rw [Measure.compProd_congr he]
    exact compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  · intro y
    by_cases hy : y ∈ s
    · rw [show D y = Measure.dirac (g y) from ite_eq_left hy, Measure.map_dirac' hf, hfg y]
    · rw [show D y = K y from ite_eq_right hy]
      exact by_contra fun h => hy (hsub h)

end NestedSampling
