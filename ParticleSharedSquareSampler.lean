module

public import ParticleSharedSquare
public import ParticleSharedSamplerLaw

/-! # The exact shared redraw on the square

The coin of the square example draws the auxiliary value from the seed.
One further uniform then redraws exactly from the strict section of that
value. Sections of arbitrarily small positive mass occur with positive
probability, and no lower bound on a section mass enters. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Shared.Square

open Pool.Square (rank measurable_rank)

/-- One measurable exact sampler for every section of the square example,
driven by the explicit coin and one further uniform. It has the shared
exact kernel and the exact section step at every cut and seed. -/
theorem exact :
    ∃ G : Aux → ℝ → ℝ × ℝ → ℝ → ℝ × ℝ,
      Measurable (fun t : Aux × ℝ × (ℝ × ℝ) × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
      (∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) rank a x) ∧
      Measurable (fun t : ℝ × (ℝ × ℝ) × ℝ × ℝ => exactDraw draw G t.1 t.2.1 t.2.2) ∧
      (∀ a x, (unitDraw.prod unitDraw).map (exactDraw draw G a x) =
        law D Q measurable_rank (a,x)) ∧
      (∀ a x, (unitDraw.prod unitDraw).map (fun e => (draw x e.1, exactDraw draw G a x e)) =
        D x ⊗ₘ (kernel Q measurable_rank).comap (fun w => (w,a,x)) measurable_prodMk_right) ∧
      ∀ a x (f : ℝ × ℝ → ℝ) (B : ℝ), Measurable f → (∀ y, |f y| ≤ B) →
        (∫ e, f (exactDraw draw G a x e) ∂unitDraw.prod unitDraw) =
          Pool.sectionStep D Q rank a f x := by
  obtain ⟨G,hG,hk⟩ := sampler Q measurable_rank
  exact ⟨G, hG, hk, measurable_exactDraw measurable_draw hG,
    fun a x => exactDraw_map measurable_rank measurable_draw draw_law hG hk a x,
    fun a x => exactDraw_exact_auxiliary measurable_rank measurable_draw draw_law hG hk a x,
    fun a x _ _ hf hb => exactDraw_law measurable_rank measurable_draw draw_law hG hk a x hf hb⟩

end ParticleReview.Shared.Square
