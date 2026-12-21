module

public import RefreshRegularity

/-! # Backward responses and record covariance for ordered refreshment products -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
namespace NestedSampling
variable {d : ℕ}

def refreshBackwardGenerator (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (s : ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  if s = 0 then fun _ => 0 else
    cutTest M (r s) (fun x => refreshProduct M Rs (r s) f x - tau M (r s) f)

/-- The earliest generator acts outermost on the terminal test. -/
def refreshOrderedResponse (M : Model d) (Rs : List (Kernel (Point d) (Point d))) {k : ℕ} (u : Fin k → ℝ) (f : Point d → ℝ) : Point d → ℝ :=
  (List.finRange k).foldr (fun i h => refreshBackwardGenerator M Rs (u i) h) f

/-- Integrate at each position against product Lebesgue measure on the ordered simplex. -/
def refreshBackwardTerm (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (t : ℝ) (f : Point d → ℝ) :
    ℕ → ℝ → Point d → ℝ
  | 0, _ => f
  | k + 1, s => fun x => ∫ u in timeSimplex (k + 1) s t, refreshOrderedResponse M Rs u f x

def refreshBackward (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (s t : ℝ) (f : Point d → ℝ) (x : Point d) : ℝ :=
  ∑' k, refreshBackwardTerm M Rs t f k s x

def refreshBackwardRegular (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (H : ℝ) : Prop :=
  ∀ (f : Point d → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ H →
    Measurable (refreshBackward M Rs s t f) ∧
    (∃ B : ℝ, ∀ u ∈ Set.Icc s t, ∀ x, |refreshBackward M Rs u t f x| ≤ B) ∧
    (∀ (k : ℕ) x, IntegrableOn (fun u => refreshOrderedResponse M Rs u f x)
      (timeSimplex (k + 1) s t)) ∧
    (∀ x, Summable (fun k => refreshBackwardTerm M Rs t f k s x)) ∧
    TendstoUniformly (fun N x => ∑ k ∈ Finset.range N, refreshBackwardTerm M Rs t f k s x)
      (refreshBackward M Rs s t f) atTop

def refreshXiCov (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (t : ℝ) (f : Point d → ℝ) (v : ℝ) (g : Point d → ℝ) : ℝ :=
  testCov (fun h => ∫ x, h x ∂M.prior) (refreshBackward M Rs 0 t f) (refreshBackward M Rs 0 v g) +
  ∫ s in Set.Ioo 0 (min t v),
    testCov (fluidLiveMean M s) (refreshBackward M Rs s t f) (refreshBackward M Rs s v g)

end NestedSampling
