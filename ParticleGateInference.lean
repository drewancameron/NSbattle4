module

public import ParticleGateBall
public import ParticleGatePrior
public import ParticleGateProduct

/-! # Physical inference with a two-coordinate covariance matrix

Fit on the N−1 labelled survivors after deleting this event’s victim. The matrix determines the probability
of each proposed displacement. The ball version also moves the boundary
of the allowed set. Only the two feature coordinates need second moments.
The score and the reported marks remain bounded. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology Set
namespace ParticleReview
open Mix.Covariance Menu

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {x y z L : E → ℝ} {K : Unit → Fin M.T → Kernel E E} {τ δ t : ℝ}

namespace Gate

def matrixFit (z : E → ℝ) (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (hτ : 0 < τ) : Selector E Shape :=
  fit z hz (features x y) (measurable_features hx hy) (shape hτ) (continuous_shape hτ)

def matrixClock (π : Measure E) (z x y : E → ℝ) (hτ : 0 < τ) : ℝ → Shape :=
  value π z (features x y) (shape hτ)

/-- The actual gate is positive on exactly this open ellipsoid in the
feature displacement. It uses the empirical covariance after deletion. -/
theorem matrixFit_ball (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (hτ : 0 < τ) (n k : ℕ) (X : Label n → E) (o : OrderCode n) (a b : E) :
    let m := fun j => physicalMean z (features x y j) X o
    let u := x a - x b
    let v := y a - y b
    0 < ((ball hx hy).prob ((matrixFit z hz hx hy hτ).c n k X o) a b : ℝ) ↔
      u^2 + v^2 + 2 * covForm m u v / (τ + trace m) < 1 :=
  (valid_physical z x y X o).ball_iff hτ _ _

end Gate

namespace Menu.Lift
open Gate
variable [IsProbabilityMeasure π] [MeasurableEq E] {D : Lift M π z K}

theorem GateInference.compare_matrix (h : D.GateInference L) (G : FilterFamily E 3)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) :
    (D.gated G).VectorComparison L (matrixFit z D.base_rank hx hy hτ)
      (matrixClock π z x y hτ) :=
  VectorInference.compare_integrable (h G) (measurable_features hx hy) (integrable_features bx by')
    (continuous_shape hτ)

theorem GateInference.compare_ball (h : D.GateInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) :
    (D.gated (ball hx hy)).VectorComparison L (matrixFit z D.base_rank hx hy hτ)
      (matrixClock π z x y hτ) :=
  h.compare_matrix (ball hx hy) hx hy bx by' hτ

theorem GateInference.compare_quadratic (h : D.GateInference L)
    (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    (hτ : 0 < τ) :
    (D.gated (quadratic hx hy)).VectorComparison L (matrixFit z D.base_rank hx hy hτ)
      (matrixClock π z x y hτ) :=
  h.compare_matrix (quadratic hx hy) hx hy bx by' hτ

/-- Uniform outer-probability convergence of the first walk kernel
after the strict hit. The two kernels use the same, arbitrary cut. -/
theorem ball_walk_stopped (D : Lift M π z K) (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π) (hτ : 0 < τ)
    (stop : (D.gated (ball hx hy)).VectorStopped L (matrixClock π z x y hτ) δ t)
    (ε : ℝ) (he : 0 < ε) :
    let C := matrixFit z D.base_rank hx hy hτ
    let H := D.gated (ball hx hy)
    let Q := fun p => (D.presentation ()).targetProduct (D.gateKernel (ball hx hy) p)
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (a : ℝ) (w : E) (u : E → ℝ),
      Measurable u ∧ (∀ b, u b ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |Q (H.nextVector C n ζ (H.targetIndex C L δ n ζ)) a u w -
          Q (matrixClock π z x y hτ t) a u w|}) atTop (𝓝 0) :=
  D.gated_product_stopped (ball hx hy) (measurable_features hx hy)
    (integrable_features bx by') (continuous_shape hτ) stop ε he

end Menu.Lift
end ParticleReview
