module

public import ParticlePoolBranches
public import ParticlePoolWeight
public import ParticleGatePrior

/-! # A finite set of conditional rank distributions

Each redraw stays in the same section of the prior. Different sections
may have different rank laws. For inference we use a finite list of
continuous conditional mass functions. The vector of probabilities is
frozen before the seed label is drawn. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Pool

variable {X : Type} [MeasurableSpace X] {r m : ℕ} {R : Kernel X X} {z : X → ℝ}

/-- Different sections can share the same index, even with distinct
redraw laws. For each seed, stability holds almost surely under its redraw law. -/
structure Fibres (R : Kernel X X) (z : X → ℝ) (r : ℕ) where
  index : X → Fin r
  measurable : Measurable index
  stable : ∀ x, ∀ᵐ y ∂R x, R y = R x
  same : ∀ x y, R y = R x → index y = index x
  q : ℝ → Fin r → ℝ
  continuous : Continuous q
  law : ∀ a x, mass (R x) z a = q a (index x)

namespace Fibres
variable (S : Fibres R z r)

def coins (m : ℕ) (a : ℝ) (j : Fin r) := weight m (S.q a j)

theorem continuous_coins (hm : 0 < m) : Continuous (S.coins m) :=
  continuous_pi fun j => (continuous_weight hm).comp ((continuous_apply j).comp S.continuous)

/-- Extend the common coin on each section symmetrically to all pairs.
The choice off the section never affects an attempted move. -/
def gate : Gate.FilterFamily X r where
  prob p x y := if S.index x = S.index y then p (S.index x) else ⟨0,le_rfl,zero_le_one⟩
  measurable := by
    have h := S.measurable
    refine Measurable.ite (measurableSet_eq_fun (h.comp measurable_snd.fst)
      (h.comp measurable_snd.snd)) ?_ measurable_const
    exact (measurable_from_prod_countable_left
      (f := fun t : (Fin r → Mix.Weight) × Fin r => t.1 t.2) measurable_pi_apply).comp
        (measurable_fst.prodMk (h.comp measurable_snd.fst))
  symm p x y := by by_cases h : S.index x = S.index y <;> simp [h,Ne.symm]
  bound := 1
  pos := zero_lt_one
  lip p q x y := by
    rw [one_mul]
    by_cases h : S.index x = S.index y
    · simp only [ite_eq_left h]
      rw [← Real.dist_eq]
      exact dist_le_pi_dist p q (S.index x)
    · simp [h,dist_nonneg]

variable [IsMarkovKernel R]

theorem coin_pow (hm : 0 < m) (a : ℝ) (x : X) :
    (1 - (S.coins m a (S.index x)).val * mass (R x) z a)^m =
      hold m (mass (R x) z a) := by
  have hq : S.q a (S.index x) ∈ Icc (0:ℝ) 1 := by
    rw [← S.law]
    refine ⟨integral_nonneg (fun y => ite_nonneg zero_le_one le_rfl),?_⟩
    simpa only [mass,Real.norm_eq_abs, probReal_univ, mul_one] using
      (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := R x)
        (f := fun y => if z y < a then (1:ℝ) else 0) (C := 1)
        (ae_of_all _ fun y => by split <;> simp))
  rw [S.law]
  exact weight_pow_of_mem hm hq

theorem coin_law (p : Mix.Weight) (x : X) :
    (unitDraw.prod (R x)).map (fun w : ℝ × X => if w.1 < p.val then w.2 else x) =
      Mix.kernel p (branches R) x := by
  have hm : Measurable (fun w : ℝ × X => if w.1 < p.val then w.2 else x) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_snd measurable_const
  ext B hB
  let A := Iio p.val
  have he : (fun w : ℝ × X => if w.1 < p.val then w.2 else x) ⁻¹' B =
      A ×ˢ B ∪ Aᶜ ×ˢ ((fun _ : X => x) ⁻¹' B) := by
    ext w
    by_cases h : w.1 < p.val
    · simp [A,h]
    · simp [A,h,le_of_not_gt h]
  have hd : Disjoint (A ×ˢ B) (Aᶜ ×ˢ ((fun _ : X => x) ⁻¹' B)) :=
    Set.disjoint_left.mpr fun _ h k => k.1 h.1
  rw [Measure.map_apply hm hB, he,measure_union hd
    (measurableSet_Iio.compl.prod (measurable_const hB)),Measure.prod_prod,Measure.prod_prod,
    Mix.coin_true,Mix.coin_false,Mix.kernel_apply,show branches R true = R from rfl,
    show branches R false = Kernel.id from rfl,Kernel.id_apply]
  rw [← Measure.map_apply measurable_const hB,Measure.map_const,measure_univ,one_smul]
  rfl

theorem gate_law (p : Fin r → Mix.Weight) (x : X) :
    Gate.kernel R (S.gate.prob p) (S.gate.section_measurable p) x =
      Mix.kernel (p (S.index x)) (branches R) x := by
  rw [Gate.kernel_apply, ← coin_law]
  apply Measure.map_congr
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (S.stable x)] with w hw
  simp [gate,S.same x w.2 hw]

end Fibres
end ParticleReview.Pool
