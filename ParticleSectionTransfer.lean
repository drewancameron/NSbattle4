module

public import ParticleSharedSubpower
public import ParticleSectionConcentration

/-! # Exact shared draws and transfer to growing pools

The same agreement through the strict hit gives the row stopping law
and the simultaneous comparison for all measurable stopped events. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Growing

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {z L : X → ℝ} [∀ w, NullSingletonClass ((Q w).map z)]
    (S : Draws D Q z ρ ν)

attribute [local irreducible] Pool.pickIndex Pool.pick

omit [IsProbabilityMeasure ν] in
/-- The exact draw retains the seed on a null section. Conditional
atomlessness supplies the bound also for parents tied at the cut. -/
theorem sectionRun (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q) (hu : π.map z = unitDraw) :
    SectionRun π (ρ.prod unitDraw) η D Q z (exactDraw S.d S.G) := by
  have hl : SectionLaw (ρ.prod unitDraw) D Q z (exactDraw S.d S.G) :=
    fun a x _ _ _ hf hb => exactDraw_law S.rank S.md S.aux S.mG S.redraw a x hf hb
  refine ⟨h,S.rank,hu,measurable_exactDraw S.md S.mG,hl,?_,?_⟩
  · refine birthBound_of_sections (ρ.prod unitDraw) S.rank ?_
      (fun a x hx f B hf hb => .inl (hl a x hx f B hf hb))
    intro x
    refine ae_of_all _ fun w => ?_
    change Q w (z ⁻¹' {z x}) = 0
    rw [← Measure.map_apply S.rank (measurableSet_singleton _),measure_singleton]
  · intro n
    filter_upwards [S.antitone π n] with ζ hζ
    exact fun j => pastOrdered_of_antitone _ _ ζ j hζ

variable [MeasurableEq X] {moments : Bool} {m : ℕ → ℕ} {δ t : ℝ}

/-- Under the joint law, rank and growth assumptions, the two stopping
inputs are the exact stopping law and its deadline miss rate. No
distributional limit for a mark enters this transfer. -/
theorem transfer_stop (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hm : ∀ A : ℝ, ∀ᶠ n in atTop, population n ^ (moments.toNat+1) *
      Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1)
    (hL : Measurable L) (stop : DirectStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ t)
    (miss : ∀ {H : ℝ}, t < H → Slice.Small π (ρ.prod unitDraw) z (exactDraw S.d S.G)
      (Slice.missed z L δ H)) :
    RowStop π (fun n => ρ.prod (blockLaw ν (m n))) z
      (fun n => auxiliary (m n) z S.d S.g) L δ t ∧ S.Tracks moments π m L δ := by
  have he : SameLaw π (fun _ => ρ.prod unitDraw) (fun n => jointLaw ρ ν (m n)) z
      (fun _ => exactDraw S.d S.G) (fun n => S.reference (m n)) :=
    fun n => S.exact_history π n (m n)
  have hp : SameLaw π (fun n => jointLaw ρ ν (m n)) (fun n => ρ.prod (blockLaw ν (m n)))
      z (fun n => S.finite (m n)) (fun n => auxiliary (m n) z S.d S.g) :=
    fun n => S.pool_history π n (m n)
  have ag := agree_of_horizon (G := fun n => S.finite (m n)) S.rank hL he
    (miss (lt_add_one t)) (S.horizon_slow h (stop.positive.trans (lt_add_one t)).le hm)
  refine ⟨?_,S.tracks ag⟩
  have aw : WeakAgreement π (fun n => jointLaw ρ ν (m n)) z
      (fun n => S.reference (m n)) (fun n => S.finite (m n)) L δ := by
    cases moments
    · exact ag
    · exact Agreement.weak ag
  exact hp.stop S.rank hL (fun n => measurable_auxiliary (m n) S.rank S.md S.mg)
    (aw.stop S.rank hL (fun n => S.measurable_finite (m n))
      (he.stop S.rank hL (fun n => S.measurable_reference (m n)) (ofDirectStop stop)))

end ParticleReview.Shared.Draws
