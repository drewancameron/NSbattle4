module

public import RefreshBackward
public import RefreshGaussian
import KernelInvariance

/-! # Gaussian specialization of the ordered backward response (G2T.31–32, G2T.50) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

theorem refreshBackwardGenerator_gaussian_eq_backwardGenerator (M : Model d) (s : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    refreshBackwardGenerator M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) s f =
      backwardGenerator M s f := by
  rw [refreshBackwardGenerator, backwardGenerator,
    refreshProduct_gaussian_eq_replacementTest M _ f hf hb]

/-- Each intermediate test remains bounded and Borel for an arbitrary fixed list
of times. Treating the trace as a scalar avoids any restriction on these times. -/
private theorem generator_borel_bound (M : Model d) (s : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Measurable (backwardGenerator M s f) ∧ ∃ B : ℝ, ∀ x, |backwardGenerator M s f x| ≤ B := by
  by_cases hs : s = 0
  · simp only [backwardGenerator, hs, ite_true]
    exact ⟨measurable_const, 0, fun _ => by simp⟩
  simp only [backwardGenerator, hs, ite_false]
  refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((measurable_iterate_attemptTest M (r s) M.T hf).sub_const _) measurable_const,
    C + |tau M (r s) f|, fun x => ?_⟩
  unfold cutTest
  split
  · exact (abs_sub ..).trans (add_le_add_left (abs_iterate_attemptTest_le M _ M.T hb x) _)
  · rw [abs_zero]
    exact add_nonneg ((abs_nonneg _).trans (hb x)) (abs_nonneg _)

/-- Pointwise equality on all tuples, hence also on every ordered simplex. -/
theorem refreshOrderedResponse_gaussian_eq_orderedResponse (M : Model d)
    {k : ℕ} (u : Fin k → ℝ) (f : Point d → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    refreshOrderedResponse M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) u f =
      orderedResponse M u f := by
  let Rs := List.replicate M.T (metropolisKernel M.toSamplerData 0)
  let G (l : List (Fin k)) := l.foldr (fun i h => backwardGenerator M (u i) h) f
  have h (l : List (Fin k)) :
      l.foldr (fun i h => refreshBackwardGenerator M Rs (u i) h) f = G l ∧
      Measurable (G l) ∧ ∃ B : ℝ, ∀ x, |G l x| ≤ B := by
    induction l with
    | nil => exact ⟨rfl,hf,C,hb⟩
    | cons i l ih =>
      obtain ⟨he,hm,B,b⟩ := ih
      refine ⟨?_,generator_borel_bound M (u i) _ hm b⟩
      rw [List.foldr_cons, he]
      exact refreshBackwardGenerator_gaussian_eq_backwardGenerator M (u i) _ hm b
  exact (h (List.finRange k)).1

theorem refreshBackwardTerm_gaussian_eq_backwardTerm (M : Model d) (t : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (k : ℕ) (s : ℝ) :
    refreshBackwardTerm M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) t f k s =
      backwardTerm M t f k s := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [refreshBackwardTerm, backwardTerm,
      refreshOrderedResponse_gaussian_eq_orderedResponse M _ f hf hb]

theorem refreshBackward_gaussian_eq_backward (M : Model d) (s t : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    refreshBackward M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) s t f =
      backward M s t f := by
  funext x
  exact tsum_congr fun k => congrFun (refreshBackwardTerm_gaussian_eq_backwardTerm M t f hf hb k s) x

/-- Both the initial and the integrated live covariance use the two original
backward responses, even for different terminal times and different tests. -/
theorem refreshXiCov_gaussian_eq_xiCov (M : Model d) (t : ℝ) (f : Point d → ℝ)
    (v : ℝ) (g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    refreshXiCov M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) t f v g =
      xiCov M t f v g := by
  simp only [refreshXiCov,xiCov,refreshBackward_gaussian_eq_backward M _ t f hf bf,
    refreshBackward_gaussian_eq_backward M _ v g hg bg]

/-- All five regularity assertions specialize to the original Gaussian ones. -/
theorem refreshBackwardRegular_gaussian_iff_backwardRegular (M : Model d) (H : ℝ) :
    refreshBackwardRegular M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) H ↔
      backwardRegular M H := by
  unfold refreshBackwardRegular backwardRegular
  refine forall_congr' fun f => forall_congr' fun hf => forall_congr' fun hb => ?_
  obtain ⟨C,b⟩ := hb
  simp only [refreshBackward_gaussian_eq_backward M _ _ f hf b,
    refreshBackwardTerm_gaussian_eq_backwardTerm M _ f hf b,
    refreshOrderedResponse_gaussian_eq_orderedResponse M _ f hf b]

end NestedSampling
