module

public import ParticleLocationProduct
public import ParticleGateInference

/-! # The next location walk at the fitted strict stop

Use the next fresh deletion order at the fitted run's own stopping
index. The outer probability bounds are simultaneous in the seed and
the measurable test, and for the full walk in every common cutoff.
The reference uses the population fit at the deterministic crossing. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Location
open Menu Gate
variable {d m : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ}
    (F : Family E π) (D : Lift M π z (fun p _ => F.kernel p))
    [D.Joint] [D.Stable] [D.LipschitzFamily]
    {f : Fin m → E → ℝ} {g : (Fin m → ℝ) → Shape} {i : ℝ → Shape} {δ t : ℝ}

/-- The attempted destination law, with its holding atom included. -/
theorem kernel_stopped (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : D.VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := fit z D.vector_measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (x : E) (s : Set E), MeasurableSet s ∧ ε ≤
      |(F.kernel (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) x).real s -
        (F.kernel (value π z f g t) x).real s|}) atTop (𝓝 0) := by
  intro C
  have h := D.fit_vector_stopped hf bf hg stop _ (div_pos hε F.pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨x,s,hs,hxs⟩
  exact (div_le_iff₀' F.pos).mpr (hxs.trans (F.kernel_variation _ _ x hs))

/-- One exceptional event controls the full strictly tested physical walk. -/
theorem product_stopped (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : D.VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := fit z D.vector_measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (a : ℝ) (x : E) (u : E → ℝ),
      Measurable u ∧ (∀ y, u y ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |product F D (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) a u x -
          product F D (value π z f g t) a u x|}) atTop (𝓝 0) := by
  intro C
  have hc : 0 < (M.T : ℝ) * F.lip := mul_pos (Nat.cast_pos.mpr M.T_pos) F.pos
  have h := D.fit_vector_stopped hf bf hg stop _ (div_pos hε hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨a,x,u,hu,bu,hux⟩
  exact (div_le_iff₀' hc).mpr (hux.trans (product_lipschitz F D _ _ a hu bu x))

/-- In particular, a positive ridge allows square-integrable fitting
coordinates and requires no rank assumption on the covariance. -/
theorem matrix_product_stopped {x y : E → ℝ} {τ : ℝ} (hx : Measurable x) (hy : Measurable y)
    (bx : MemLp x 2 π) (by' : MemLp y 2 π) (hτ : 0 < τ)
    (stop : D.VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := matrixFit z D.vector_measurable_rank hx hy hτ
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (a : ℝ) (b : E) (u : E → ℝ),
      Measurable u ∧ (∀ c, u c ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |product F D (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) a u b -
          product F D (matrixClock π z x y hτ t) a u b|}) atTop (𝓝 0) :=
  product_stopped F D (Mix.Covariance.measurable_features hx hy)
    (Mix.Covariance.integrable_features bx by') (continuous_shape hτ) stop ε hε

end ParticleReview.Location
