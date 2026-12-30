module

public import ParticleHardInference
public import ParticleHardProduct

/-! # Strict product at the first positive stop

For a continuous fit the comparison concerns the vector for the next
event, including its own fresh order. The same strict cut is used in
the two operators. The exceptional event is measured in outer probability. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift

variable {d m r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ}
    {K : Unit → Fin M.T → Kernel E E} {D : Lift M π z K}
    {B δ t : ℝ} {f : Fin m → E → ℝ} {g : (Fin m → ℝ) → Fin r → Mix.Weight}
    {i : ℝ → Fin r → Mix.Weight}

theorem Projects.product_stopped (hd : D.Projects) (G : Gate.Screen E r)
    (hB : 0 < B) (ha : ∀ j, Hard.Averaged G (K () j) B)
    (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π) (hg : Continuous g)
    (stop : (D.screened G).VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.fit z D.base_rank f hf g hg
    let H := D.screened G
    let Q := fun p => (D.presentation ()).targetProduct (D.screenKernel G p)
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (a : ℝ) (x : E) (u : E → ℝ),
      Measurable u ∧ (∀ y, u y ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |Q (H.nextVector C n ζ (H.targetIndex C L δ n ζ)) a u x -
          Q (Gate.value π z f g t) a u x|}) atTop (𝓝 0) := by
  intro C H Q
  let := D.averagedFamily G hd hB ha
  have hc : 0 < (M.T : ℝ) * B := mul_pos (by exact_mod_cast M.T_pos) hB
  have h := (D.screened G).fit_vector_stopped hf bf hg stop _ (div_pos hε hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨a,x,u,hu,bu,hux⟩
  apply (div_le_iff₀' hc).mpr
  refine hux.trans ?_
  rw [mul_assoc]
  exact Hard.targetProduct_linear (D.presentation ()) G a (K ()) D.base_markov _ _
    (fun j => ha j _ _) hu bu x

end ParticleReview.Menu.Lift
