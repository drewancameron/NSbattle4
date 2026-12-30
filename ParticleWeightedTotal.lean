module

public import ParticleWeightedApprox

/-! # Weak inference at a strict hit from a finite-horizon approximation

Only the uncapped search needs localisation to the approximation horizon.
A finite search with a positive margin uses the uncapped result by agreement
outside the deadline miss. Its deadlines may grow arbitrarily fast. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

variable {Y : Type*} [MeasurableSpace Y] [MeasurableEq (ℝ × Y)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {m : ℕ} {hm : 0 < m}
    {D : Run ν down hm} {δ t H : ℝ} {u : ℝ × Y → ℝ}

omit [MeasurableEq (ℝ × Y)] in
private theorem hit_late (stop : D.MixStopped up (reference (prior ν) down) δ t)
    (C : Selector (ℝ × Y) Mix.Weight) (ht : t < H) :
    Tendsto (fun n => (targetLaw (Plateau.witness m hm) (prior ν) n).real
      {ζ | completed n H < D.mixed.targetIndex C up δ n ζ}) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (stop.consistent C (H-t) (sub_pos.mpr ht))
  rw [ENNReal.toReal_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) h
  intro ζ hz
  let k := D.mixed.targetIndex C up δ n ζ
  have hN : 0 < population n := by unfold population; positivity
  have hh : H < (k:ℝ) / population n := (lt_div_iff₀' hN).mpr (Nat.lt_of_floor_lt hz)
  exact (sub_le_sub hh.le (le_refl t)).trans (le_abs_self _)

/-- A single variance works at both strict searches for all selectors
tracking the same reference. The mark can be signed and unbounded. -/
theorem RootApprox.total (hu : RootApprox D H u) (hδ : 0 < δ)
    (stop : D.MixStopped up (reference (prior ν) down) δ t) (ht : t < H) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, D.TracksWeight C (reference (prior ν) down) →
      let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × Y) n → ℕ =>
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
          (D.mixed.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂prior ν))
          atTop id (targetLaw (Plateau.witness m hm) (prior ν)) (gaussianReal 0 V.toNNReal)
      R (D.mixed.targetIndex C up δ) ∧ ∀ b : ℕ → ℝ, (∃ a > t, ∀ᶠ n in atTop, a ≤ b n) →
        R (fun n => D.mixed.deadlineIndex C up δ (b n) n) := by
  have := D.mixedJoint
  have := D.mixedStable
  have := D.mixedControlled
  obtain ⟨hm,_,v,hv,bv,mv,ev⟩ := hu
  have h := increasing ν
  refine stop.total_approximation measurable_up h.nonneg h.bound hδ
    ⟨_,(h.compare D).reference⟩ hm v hv bv mv ?_
  intro C _ ε hε η hη
  filter_upwards [ev C ε hε _ (half_pos hη)] with k hk
  filter_upwards [(hit_late stop C ht).eventually_lt_const (half_pos hη)] with n hl
  have hn := hk n
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hl.le).trans_eq (add_halves η)))
  intro ζ hζ
  by_cases hj : D.mixed.targetIndex C up δ n ζ ≤ completed n H
  · exact Or.inl ⟨_,hj,hζ⟩
  exact Or.inr (lt_of_not_ge hj)

end ParticleReview.Intrinsic
