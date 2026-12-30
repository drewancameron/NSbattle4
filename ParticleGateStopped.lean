module

public import ParticleGateBalance
public import ParticleGateDefs
public import ParticleGateFeature

/-! # The next physical proposal at a strict stop

At the fitted row's own stopping index the next vector gives uniformly
consistent acceptance probabilities. The same event controls all
starting points, attempt positions and measurable destination sets.
For a set containing the seed, use its complement so that changes in
the rejection mass do not introduce an extra factor of two. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d m r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Gate
variable (K : Kernel E E) [IsMarkovKernel K]
    (p q : E → E → Mix.Weight)
    (hp : Measurable (Function.uncurry p)) (hq : Measurable (Function.uncurry q))

theorem kernel_real_of_notMem (x : E) {s : Set E} (hs : MeasurableSet s) (hx : x ∉ s) :
    (kernel K p hp x).real s = ∫ y in s, (p x y : ℝ) ∂K x := by
  rw [measureReal_def,kernel_apply_set K p hp x hs,indicator_of_notMem hx,add_zero]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => (p x y).2.1)
    (measurable_subtype_coe.comp hp.of_uncurry_left).aestronglyMeasurable).symm

/-- One common bound on all event probabilities, including all diagonal
mass. The same bound holds after any common measurable destination map. -/
theorem kernel_real_le (x : E) {b : ℝ} (h : ∀ y, |(p x y : ℝ) - (q x y : ℝ)| ≤ b)
    {s : Set E} (hs : MeasurableSet s) :
    |(kernel K p hp x).real s - (kernel K q hq x).real s| ≤ b := by
  have hi (u : E → E → Mix.Weight) (hu : Measurable (Function.uncurry u)) (t : Set E) :
      Integrable (fun y => (u x y : ℝ)) ((K x).restrict t) := by
    refine .of_bound (measurable_subtype_coe.comp hu.of_uncurry_left).aestronglyMeasurable 1
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (u x y).2.1]
    exact (u x y).2.2
  have h₀ (t : Set E) (ht : MeasurableSet t) (hx : x ∉ t) :
      |(kernel K p hp x).real t - (kernel K q hq x).real t| ≤ b := by
    rw [kernel_real_of_notMem K p hp x ht hx,kernel_real_of_notMem K q hq x ht hx,
      ← integral_sub (hi p hp t) (hi q hq t),← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := b)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h y)).trans ?_
    rw [measureReal_restrict_apply_univ]
    exact mul_le_of_le_one_right ((abs_nonneg _).trans (h x)) measureReal_le_one
  by_cases hx : x ∈ s
  · have hc := h₀ sᶜ hs.compl (fun hn => hn hx)
    rwa [probReal_compl_eq_one_sub hs,probReal_compl_eq_one_sub hs,
      sub_sub_sub_cancel_left,abs_sub_comm] at hc
  exact h₀ s hs hx

theorem FilterFamily.kernel_lipschitz (G : FilterFamily E r) (p q : Fin r → Mix.Weight)
    (x : E) {s : Set E} (hs : MeasurableSet s) :
    |(kernel K (G.prob p) (G.section_measurable p) x).real s -
      (kernel K (G.prob q) (G.section_measurable q) x).real s| ≤ G.bound * dist p q :=
  kernel_real_le K _ _ _ _ x (G.lip p q x) hs

end Gate

namespace Menu.Lift
variable {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ}
    {K : (Fin r → Mix.Weight) → Fin M.T → Kernel E E}
    (D : Lift M π z K) [D.Joint] [D.Stable] [D.LipschitzFamily] [MeasurableEq E]
    (G : Gate.FilterFamily E r)
    {f : Fin m → E → ℝ} {g : (Fin m → ℝ) → Fin r → Mix.Weight}
    {i : ℝ → Fin r → Mix.Weight} {δ t : ℝ}

/-- At the fitted row's first hit, compare the next acceptance function
with the reference at the crossing in outer probability, simultaneously
for all endpoints. This concerns the gate before the strict rank test. -/
theorem fit_prob_stopped (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : D.VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.fit z D.vector_measurable_rank f hf g hg
    Tendsto (fun n => targetLaw M π n {ζ | ∃ x y : E,
      ε ≤ |(G.prob (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) x y : ℝ) -
        (G.prob (Gate.value π z f g t) x y : ℝ)|}) atTop (𝓝 0) := by
  intro C
  have h := D.fit_vector_stopped hf bf hg stop _ (div_pos hε G.pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨x,y,hxy⟩
  exact (div_le_iff₀' G.pos).mpr (hxy.trans (G.lip _ _ x y))

/-- Total variation consistency in outer probability, uniformly over every
base attempt and seed. This is the attempted destination law before the
strict cut. A common cut can also be applied by taking preimages. -/
theorem fit_kernel_stopped (R : Fin M.T → Kernel E E) (hR : ∀ j, IsMarkovKernel (R j))
    (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π)
    (hg : Continuous g) (stop : D.VectorStopped L i δ t) (ε : ℝ) (hε : 0 < ε) :
    let C := Gate.fit z D.vector_measurable_rank f hf g hg
    let Q := fun p j => @Gate.kernel E _ (R j) (hR j) (G.prob p) (G.section_measurable p)
    Tendsto (fun n => targetLaw M π n {ζ | ∃ (j : Fin M.T) (x : E) (s : Set E),
      MeasurableSet s ∧ ε ≤
        |(Q (D.nextVector C n ζ (D.targetIndex C L δ n ζ)) j x).real s -
          (Q (Gate.value π z f g t) j x).real s|}) atTop (𝓝 0) := by
  intro C Q
  have h := D.fit_vector_stopped hf bf hg stop _ (div_pos hε G.pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => measure_mono ?_
  rintro ζ ⟨j,x,s,hs,hxs⟩
  let := hR j
  exact (div_le_iff₀' G.pos).mpr (hxs.trans (G.kernel_lipschitz (R j) _ _ x hs))

end Menu.Lift
end ParticleReview
