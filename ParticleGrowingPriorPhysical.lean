module

public import ParticleGrowingBridge

/-! # Physical reports when the rank carries a tie uniform -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
open Pool

variable {X U : Type} {Ω : ℕ → Type} [MeasurableSpace X] [MeasurableSpace U]
    [∀ n, MeasurableSpace (Ω n)]
    {π : Measure X} [IsProbabilityMeasure π] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {ν : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (ν n)]
    {L : X → ℝ} {J : ℝ → X × ℝ → U → X × ℝ}
    {P : ∀ n, ℝ → X × ℝ → Ω n → X × ℝ} {moments : Bool} {δ : ℝ}

/-- Remove the tie coordinate from both centres, keeping the same
crossing for every bounded physical mark on both samplers. -/
theorem Comparison.physical
    (h : Comparison moments (π.prod unitDraw) ρ ν (RandomRank.rank π L) (L ∘ Prod.fst) J P)
    (hδ : 0 < δ) :
    let z := RandomRank.rank π L
    ∃ t, DirectStop (π.prod unitDraw) ρ z J (L ∘ Prod.fst) δ t ∧
      RowStop (π.prod unitDraw) ν z P (L ∘ Prod.fst) δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ B : ℝ, ∀ x, |u x| ≤ B) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
          DirectReports (π.prod unitDraw) ρ z J (L ∘ Prod.fst) (u ∘ Prod.fst)
            δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W ∧
          Reports moments (π.prod unitDraw) ν z P (L ∘ Prod.fst) (u ∘ Prod.fst)
            δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨t,ht,ht',reports⟩ := h hδ
  refine ⟨t,ht,ht',fun {u} hu bu => ?_⟩
  obtain ⟨B,hb⟩ := bu
  obtain ⟨V,W,hV,hW,hr⟩ := reports (hu.comp measurable_fst) ⟨B,fun _ => hb _⟩
  have he (f : X → ℝ) : (∫ x, f x.1 ∂π.prod unitDraw) = ∫ x, f x ∂π := by
    simp [integral_fun_fst]
  refine ⟨V,W,hV,hW,?_⟩
  simp only [Function.comp_apply] at hr
  rw [he u,he (fun x => L x * u x),he L] at hr
  exact hr

end ParticleReview.Growing
