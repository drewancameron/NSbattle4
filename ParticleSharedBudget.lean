module

public import ParticleSharedBudgetScalar
public import ParticleSectionMaxMix

/-! # A seed-dependent bound uniform over all admissible cuts

The random auxiliary has its actual conditional law given the parent. Its
section is held fixed for the entire pool. Evaluating the seed coefficient
at the parent's rank removes the cut from the estimate. Jensen and reversal
of the joint law reduce the prior moment to one uniform integral. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Shared

variable {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (m : ℕ) {z : X → ℝ}

def budget (z : X → ℝ) (x : X) : ℝ :=
  ∫ w, Pool.hold m (Pool.mass (Q w) z (z x)) ∂D x

private theorem measurable_seed_hold (hz : Measurable z) :
    Measurable (fun t : X × W => Pool.hold m (Pool.mass (Q t.2) z (z t.1))) :=
  (continuous_hold m).measurable.comp ((measurable_mass Q hz).comp
    (measurable_snd.prodMk (hz.comp measurable_fst)))

theorem measurable_budget (hz : Measurable z) : Measurable (budget D Q m z) :=
  ((measurable_seed_hold Q m hz).stronglyMeasurable.integral_kernel_prod_right'
    (κ := D)).measurable

private theorem seed_hold_mem (hz : Measurable z) (x : X) (w : W) :
    Pool.hold m (Pool.mass (Q w) z (z x)) ∈ Icc (0:ℝ) 1 := by
  apply hold_mem
  rw [mass_eq _ hz]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

private theorem abs_unit {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : |a| ≤ 1 := by
  rw [abs_of_nonneg ha.1]
  exact ha.2

theorem budget_mem (hz : Measurable z) (x : X) : budget D Q m z x ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun w => (seed_hold_mem Q m hz x w).1),
    (le_abs_self _).trans (Pool.abs_expect_le (D x)
      (fun w => abs_unit (seed_hold_mem Q m hz x w)))⟩

/-- A section with zero passing probability gives no disagreement. -/
theorem budget_dominates (hz : Measurable z) {a : ℝ} {x : X} (hx : z x ≤ a) :
    (∫ w, if Pool.mass (Q w) z a = 0 then (0:ℝ)
      else Pool.hold m (Pool.mass (Q w) z a) ∂D x) ≤ budget D Q m z x := by
  have hi : Integrable (fun w => Pool.hold m (Pool.mass (Q w) z (z x))) (D x) :=
    .of_bound ((measurable_seed_hold Q m hz).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun w => abs_unit (seed_hold_mem Q m hz x w))
  have hb (w) : Pool.mass (Q w) z a ∈ Icc (0:ℝ) 1 := by
    rw [mass_eq _ hz]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  refine integral_mono_of_nonneg ?_ hi ?_
  · refine ae_of_all _ fun w => ?_
    dsimp only [Pi.zero_apply]
    split
    · exact le_rfl
    · exact (hold_mem m (hb w)).1
  · refine ae_of_all _ fun w => ?_
    dsimp only [Pi.zero_apply]
    split
    · exact (seed_hold_mem Q m hz x w).1
    · apply hold_antitone m _ (hb w).2
      rw [mass_eq _ hz, mass_eq _ hz]
      exact Slice.cdf_mono (Q w) z hx

variable {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]

private theorem joint_jensen (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    {p : ℝ} (hp : 1 < p) {g : X × W → ℝ} (hg : Measurable g)
    (hu : ∀ t, g t ∈ Icc (0:ℝ) 1) :
    (∫ x, (∫ w, g (x,w) ∂D x) ^ p ∂π) ≤ ∫ w, ∫ x, g (x,w) ^ p ∂Q w ∂ν := by
  have hn (t : X × W) : 0 ≤ g t ^ p := Real.rpow_nonneg (hu t).1 _
  have hb (t : X × W) : |g t ^ p| ≤ 1 :=
    abs_unit ⟨hn t, Real.rpow_le_one (hu t).1 (hu t).2 (zero_le_one.trans hp.le)⟩
  have hs := hg.pow_const p
  have hi : Integrable (fun x => ∫ w, g (x,w) ^ p ∂D x) π :=
    .of_bound (hs.stronglyMeasurable.integral_kernel_prod_right' (κ := D)).aestronglyMeasurable
      1 (ae_of_all _ fun x => Pool.abs_expect_le (D x) (fun w => hb (x,w)))
  refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
    Real.rpow_nonneg (integral_nonneg (fun w => (hu (x,w)).1)) p) hi (ae_of_all _ fun x =>
      Pool.bounded_rpow_jensen (D x) hp.le (hg.comp (measurable_const.prodMk measurable_id))
        (fun w => (hu (x,w)).1) (fun w => abs_unit (hu (x,w))))).trans_eq (Pool.joint_integral h hs hb)

theorem budget_lp (m : ℕ) (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) {p : ℝ} (hp : 1 < p)
    (hz : Measurable z) [ha : ∀ w, NullSingletonClass ((Q w).map z)] :
    (∫ x, budget D Q m z x ^ p ∂π) ≤ (1 + 1 / (p-1)) / ((m : ℝ)+1) := by
  refine (joint_jensen h hp (measurable_seed_hold Q m hz)
    (fun t => seed_hold_mem Q m hz t.1 t.2)).trans ?_
  have bound (w : W) := @hold_section_lp X _ (Q w) _ m p hp z hz (ha w)
  refine (integral_mono_of_nonneg ?_
    (integrable_const ((1 + 1 / (p-1)) / ((m : ℝ)+1))) (ae_of_all _ bound)).trans_eq ?_
  · exact ae_of_all _ fun w => integral_nonneg fun x =>
      Real.rpow_nonneg (seed_hold_mem Q m hz x w).1 p
  rw [integral_const,probReal_univ,one_smul]

end ParticleReview.Shared
