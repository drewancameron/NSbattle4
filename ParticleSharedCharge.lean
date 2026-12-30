module

public import ParticleGrowingIndex
public import ParticleSharedBudgetScalar

/-! # Conditional disagreement with a shared auxiliary

A null strict section costs zero. Even if the seed index wins, the exact
fallback draw holds the same seed almost surely. This gives convergence
of the averaged bound at every cut and seed without a section floor.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Shared
open Growing

def charge (m : ℕ) (q : ℝ) : ℝ := if q = 0 then 0 else Pool.hold m q

theorem measurable_charge (m : ℕ) : Measurable (charge m) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
    measurable_const (continuous_hold m).measurable

theorem charge_mem (m : ℕ) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    charge m q ∈ Icc (0:ℝ) 1 := by
  unfold charge
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact hold_mem m hq

theorem charge_tendsto {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    Tendsto (fun m => charge m q) atTop (𝓝 0) := by
  by_cases he : q = 0
  · simp [charge,he]
  have hp : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm he)
  have ht : Tendsto (fun m : ℕ => (m:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hb := (ht.const_div_atTop 1).div_const q
  rw [zero_div] at hb
  refine squeeze_zero (fun m => (charge_mem m hq).1) (fun m => ?_) hb
  rw [charge,ite_eq_right he]
  exact (le_div_iff₀' hp).mpr (Pool.hold_mass_le m hq)

variable {X W V : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace V]
    {z : X → ℝ} {g : V → X} {G : ℝ → X → ℝ → X} {a : ℝ} {x : X}
    {μ : Measure X} {ν : Measure V} [IsProbabilityMeasure ν]

/-- The same conditional error bound also vanishes when the conditional
mass is exactly zero. Fresh winners agree pointwise in the coupling. -/
theorem charge_le [MeasurableSingletonClass X] (m : ℕ) (hz : Measurable z)
    (hg : Measurable g) (hν : ν.map g = μ) (hG : Measurable (G a x))
    (he : unitDraw.map (G a x) = Slice.exact μ z a x) :
    (indexLaw ν m).real
        {w | coupled m z g G a x w ≠ Pool.pick z a x (g ∘ w.1.1) w.1.2} ≤
      charge m (Pool.mass μ z a) := by
  unfold charge
  split
  next h =>
    have : IsProbabilityMeasure μ := hν ▸ (inferInstance : IsProbabilityMeasure (ν.map g))
    rw [Slice.exact_null ((mass_eq_zero_iff μ hz a).mp h)] at he
    have hdraw : ∀ᵐ y ∂unitDraw.map (G a x), y = x := by
      rw [he,ae_dirac_eq]
      simp
    have hs : MeasurePreserving Prod.snd (indexLaw ν m) unitDraw := measurePreserving_snd
    apply le_of_eq
    rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs.quasiMeasurePreserving.ae (ae_of_ae_map hG.aemeasurable hdraw)]
      with w hw
    intro hne
    have hi : Pool.pickIndex z a (g ∘ w.1.1) w.1.2 = 0 := disagree_subset m z g G a x hne
    apply hne
    rw [coupled_of_seed (show w ∈ seedWins m z g a from hi),Pool.pick,hi,Fin.cons_zero]
    exact hw
  exact coupled_ne_pick_le m hz hg hν G a x

variable (D : Kernel X W) (Q : Kernel W X)

def cost (D : Kernel X W) (Q : Kernel W X) (m : ℕ) (z : X → ℝ) (s : ℝ × X) : ℝ :=
  ∫ w, charge m (Pool.mass (Q w) z s.1) ∂D s.2

variable [IsMarkovKernel D] [IsMarkovKernel Q]

theorem measurable_cost (hz : Measurable z) (m : ℕ) :
    Measurable (cost D Q m z) := by
  have h : Measurable (fun t : (ℝ × X) × W =>
      charge m (Pool.mass (Q t.2) z t.1.1)) :=
    (measurable_charge m).comp ((measurable_mass Q hz).comp
      (measurable_snd.prodMk measurable_fst.fst))
  exact (h.stronglyMeasurable.integral_kernel_prod_right'
    (κ := D.comap Prod.snd measurable_snd)).measurable

private theorem section_mem (hz : Measurable z) (s : ℝ × X) (w : W) :
    Pool.mass (Q w) z s.1 ∈ Icc (0:ℝ) 1 := by
  rw [mass_eq _ hz]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

private theorem measurable_section_charge (hz : Measurable z) (m : ℕ) (s : ℝ × X) :
    Measurable (fun w => charge m (Pool.mass (Q w) z s.1)) :=
  (measurable_charge m).comp ((measurable_mass Q hz).comp (measurable_id.prodMk measurable_const))

theorem cost_mem (hz : Measurable z) (m : ℕ) (s : ℝ × X) :
    cost D Q m z s ∈ Icc (0:ℝ) 1 := by
  have hb (w : W) := charge_mem m (section_mem Q hz s w)
  refine ⟨integral_nonneg fun w => (hb w).1,?_⟩
  have hi : Integrable (fun w => charge m (Pool.mass (Q w) z s.1)) (D s.2) :=
    Integrable.of_bound (measurable_section_charge Q hz m s).aestronglyMeasurable 1
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hb w).1]; exact (hb w).2)
  exact (integral_mono hi (integrable_const (1:ℝ)) (fun w => (hb w).2)).trans_eq (by simp)

theorem cost_tendsto (hz : Measurable z) (s : ℝ × X) :
    Tendsto (fun m => cost D Q m z s) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := D s.2)
    (F := fun m w => charge m (Pool.mass (Q w) z s.1)) (f := fun _ => (0:ℝ))
    (fun _ => 1) (fun m => (measurable_section_charge Q hz m s).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun w => ?_)
    (ae_of_all _ fun w => charge_tendsto (section_mem Q hz s w))
  · simpa [cost] using h
  have hb := charge_mem m (section_mem Q hz s w)
  rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
  exact hb.2

end ParticleReview.Shared
