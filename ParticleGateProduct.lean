module

public import ParticleGateLift
public import ParticleGateStopped
public import ParticleHardProduct

/-! # The complete strict physical walk at a stopped fit

Each pair of gates differs by at most e on the same pair of physical
endpoints. Conditional on the base proposal, the two Bernoulli decisions
agree with probability at least 1−e. Applying that estimate backwards
through the ordered attempts gives 1−(1−e)^T for any terminal reward in
[0,1]. Both walks use the same strict cut, which may vary in the supremum.
The conclusion concerns the laws of the walks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d m r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Gate

variable {S : RefreshSchedule M} (P : Conull.Presentation S E)
    (G : FilterFamily E r) (a : ℝ)

/-- The base attempts may differ with the position in the schedule.
One vector controls the acceptance probabilities for the entire walk. -/
def FilterFamily.attempts {n : ℕ} (G : FilterFamily E r) (R : Fin n → Kernel E E)
    (hR : ∀ j, IsMarkovKernel (R j)) (p : Fin r → Mix.Weight) (j : Fin n) : Kernel E E :=
  G.toScreen.attempts R hR p j

variable (R : Fin M.T → Kernel E E) (hR : ∀ j, IsMarkovKernel (R j))

private theorem integrated_error (p q : Fin r → Mix.Weight) {e : ℝ}
    (hpq : ∀ x y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ≤ e)
    (K : Kernel E E) (hK : IsMarkovKernel K) (x : E) :
    (∫ y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ∂K x) ≤ e := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := e)
    (ae_of_all _ fun y => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs,abs_abs]
  exact hpq x y

/-- A uniform error per gate gives a bound over the entire ordered
product. The parameter e may come from any bound on the two gates. -/
theorem targetProduct_bound (p q : Fin r → Mix.Weight) {e : ℝ} (he : e ≤ 1)
    (hpq : ∀ x y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ≤ e)
    {u : E → ℝ} (hu : Measurable u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (x : E) :
    |P.targetProduct (G.attempts R hR p) a u x -
      P.targetProduct (G.attempts R hR q) a u x| ≤ 1 - (1-e)^M.T := by
  exact Hard.targetProduct_bound P G.toScreen a R hR p q he
    (fun j => integrated_error G p q hpq (R j) (hR j)) hu bu x

/-- The linear consequence is uniform even for large vector errors. -/
theorem targetProduct_lipschitz (p q : Fin r → Mix.Weight)
    {u : E → ℝ} (hu : Measurable u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (x : E) :
    |P.targetProduct (G.attempts R hR p) a u x -
      P.targetProduct (G.attempts R hR q) a u x| ≤ (M.T * G.bound) * dist p q := by
  rw [mul_assoc]
  exact Hard.targetProduct_linear P G.toScreen a R hR p q
    (fun j => integrated_error G p q (G.lip p q) (R j) (hR j)) hu bu x

end Gate

namespace Menu.Lift
variable {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ}
    {K : Unit → Fin M.T → Kernel E E}
    (D : Lift M π z K) (G : Gate.FilterFamily E r)
    [(D.gated G).LipschitzFamily] [MeasurableEq E]
    {f : Fin m → E → ℝ} {g : (Fin m → ℝ) → Fin r → Mix.Weight}
    {i : ℝ → Fin r → Mix.Weight} {δ t : ℝ}

/-- The next physical walk at the actual stop, compared to the walk
with its vector frozen at the limiting cut means. The common cut and
the seed can be selected after the fitted vector has been observed. -/
theorem gated_product_stopped (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : (D.gated G).VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.fit z D.base_rank f hf g hg
    let H := D.gated G
    let Q := fun p => (D.presentation ()).targetProduct (D.gateKernel G p)
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (a : ℝ) (x : E) (u : E → ℝ),
      Measurable u ∧ (∀ y, u y ∈ Icc (0:ℝ) 1) ∧ ε ≤
        |Q (H.nextVector C n ζ (H.targetIndex C L δ n ζ)) a u x -
          Q (Gate.value π z f g t) a u x|}) atTop (𝓝 0) := by
  intro C H Q
  have hc : 0 < (M.T : ℝ) * G.bound := mul_pos (by exact_mod_cast M.T_pos) G.pos
  have h := (D.gated G).fit_vector_stopped hf bf hg stop _ (div_pos hε hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨a,x,u,hu,bu,hux⟩
  exact (div_le_iff₀' hc).mpr (hux.trans (Gate.targetProduct_lipschitz
    (D.presentation ()) G a (K ()) D.base_markov _ _ hu bu x))

end Menu.Lift
end ParticleReview
