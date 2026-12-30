module

public import ParticlePoolEndpoint

/-! # Physical centres when the tie coordinate is carried

The state of the sampler includes the tie coordinate. Both the reported
mark and the likelihood can ignore it, and both centres then use only
the original prior. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {m : ℕ}
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Kernel (X × ℝ) (X × ℝ)} [IsMarkovKernel R] {L : X → ℝ}
    {g : X × ℝ → Ω → X × ℝ} {δ : ℝ}

/-- One crossing precedes all bounded physical marks. -/
theorem Inference.physical {hm : 0 < m}
    (h : Inference hm (π.prod unitDraw) (RandomRank.rank π L) (L ∘ Prod.fst) R μ g)
    (hδ : 0 < δ) :
    let z := RandomRank.rank π L
    let F := sample m z g
    ∃ t, DirectStop (π.prod unitDraw) (blockLaw μ m) z F (L ∘ Prod.fst) δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
          DirectReports (π.prod unitDraw) (blockLaw μ m) z F (L ∘ Prod.fst)
            (u ∘ Prod.fst) δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨t,ht,reports⟩ := h.stopped hδ
  refine ⟨t,ht,fun {u} hu bu => ?_⟩
  obtain ⟨B,hb⟩ := bu
  obtain ⟨V,W,hV,hW,hr⟩ := reports (hu.comp measurable_fst) ⟨B,fun _ => hb _⟩
  have he (f : X → ℝ) : (∫ p, f p.1 ∂π.prod unitDraw) = ∫ x, f x ∂π := by
    simp [integral_fun_fst]
  refine ⟨V,W,hV,hW,?_⟩
  simp only [Function.comp_apply] at hr
  rw [he u,he (fun x => L x * u x),he L] at hr
  exact hr

end ParticleReview.Pool
