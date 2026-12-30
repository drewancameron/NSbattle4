module

public import ParticleSectionEndpoint

/-! # Physical centres with a carried tie coordinate

The kernel hypotheses apply on pairs, including atomlessness of the
conditional rank. The score itself may have atoms. Both report centres
are integrals over the original prior. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location Growing

attribute [local irreducible] Pool.pickIndex Pool.pick
variable {X W U V : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel (X × ℝ) W} {Q : Kernel W (X × ℝ)} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {L : X → ℝ} [∀ w, NullSingletonClass ((Q w).map (RandomRank.rank π L))]
    {δ : ℝ} {moments : Bool} {m : ℕ → ℕ}

/-- One crossing and both tail bounds, including triangular deadlines. -/
theorem section_score (S : Draws D Q (RandomRank.rank π L) ρ ν)
    (h : ((π.prod unitDraw) ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hm : ∀ A : ℝ, ∀ᶠ n in atTop, population n ^ (moments.toNat+1) *
      Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) (hδ : 0 < δ) :
    let z := RandomRank.rank π L
    let l := L ∘ Prod.fst
    ∃ t, SectionStop (π.prod unitDraw) (ρ.prod unitDraw) z (exactDraw S.d S.G) l δ t ∧
      RowStop (π.prod unitDraw) (fun n => ρ.prod (blockLaw ν (m n))) z
        (fun n => auxiliary (m n) z S.d S.g) l δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) → ∀ {ε : ℝ}, 0 < ε →
        let R := fun J : ∀ n, History (X × ℝ) n → ℕ =>
          let E := fun n => {P |
            ε ≤ |History.total z (u ∘ Prod.fst) n (J n P) P - ∫ x, u x ∂π| ∨
            ε ≤ |History.posterior z l (u ∘ Prod.fst) n (J n P) P -
              (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)|}
          Slice.Small (π.prod unitDraw) (ρ.prod unitDraw) z (exactDraw S.d S.G) E ∧
            S.PoolSmall moments (π.prod unitDraw) m E
        R (History.index z l δ) ∧ ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
          R (fun n => History.deadline z l δ (b n) n) := by
  intro z l
  obtain ⟨B,bL⟩ := hb
  obtain ⟨t,stop,arr,cmp⟩ := S.section_laws h (RandomRank.map_rank π hL) hm
    (hL.comp measurable_fst) (fun p => h0 p.1) ⟨B,fun p => bL p.1⟩
    ha measureReal_le_one (Menu.positive_rank_iff π hL h0) hδ
  refine ⟨t,stop,arr,fun {u} hu bu {ε} hε => ?_⟩
  obtain ⟨U,hU⟩ := bu
  have bv : ∃ C : ℝ, ∀ p : X × ℝ, |(u ∘ Prod.fst) p| ≤ C := ⟨U,fun p => hU p.1⟩
  have ex := stop.reports (hu.comp measurable_fst) bv hε
  have po := cmp.reports stop.totals stop.score stop.bounded stop.positive stop.stop.positive
    stop.miss (hu.comp measurable_fst) bv hε
  have he (g : X → ℝ) : (∫ x, g x.1 ∂π.prod unitDraw) = ∫ x, g x ∂π := by
    simp [integral_fun_fst]
  simp only [Function.comp_apply] at ex po
  rw [he u,he (fun x => L x * u x),he L] at ex po
  exact ⟨⟨ex.1,po.1⟩,fun b hb => ⟨ex.2 b hb,po.2 b hb⟩⟩

end ParticleReview.Shared.Draws
