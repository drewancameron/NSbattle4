module

public import ParticleHardTruncate
public import ParticleHardReports

/-! # Hard proposals on any positive-mass truncation of the square

Choose the truncation before the redraw and the fit. The rank, base
proposal, survivor reference and report centres all use the conditional
prior. The Lipschitz constant may depend on its original mass. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Hard
open CurvedRidge Menu Gate
variable {A : Set (ℝ × ℝ)} {m : ℕ} {L : ℝ × ℝ → ℝ}

/-- No regularity of the boundary or connectedness of A is needed.
A single lift covers both regularised and raw coordinate fits. -/
theorem truncated_ridge (hA : MeasurableSet A) (ha : 0 < prior.real A) (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    let z := RandomRank.scoreRank π score
    ∃ D : Lift (Plateau.witness m hm) π z
        (Gate.base hm (fun _ => Kernel.const _ π)),
      D.MeanInference score ∧
      (D.screened ellipsoid).BorelVectorComparison score
        (Gate.rawFit z D.base_rank measurable_fst measurable_snd)
        (Gate.value π z (Mix.Covariance.features Prod.fst Prod.snd) Gate.rawShape) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), (D.screened ellipsoid).VectorComparison score
        (matrixFit z D.base_rank measurable_fst measurable_snd hτ)
        (matrixClock π z Prod.fst Prod.snd hτ) := by
  intro π hπ z
  let := truncated_atomless hA ha
  obtain ⟨D,h⟩ := Hard.atomlessCLT π measurable_score (fun a => (score_pos a).le) score_bound hm
  have hb : 0 < (prior.real A)⁻¹ * 64 := by positivity
  obtain ⟨hx,hy⟩ := truncated_coordinates hA ha
  have hg := truncated_averaged hA ha
  refine ⟨D,h,h.compare_raw ellipsoid hb (fun _ => hg) measurable_fst measurable_snd hx hy,?_⟩
  exact fun {_} hτ => h.compare_matrix ellipsoid hb (fun _ => hg)
    measurable_fst measurable_snd hx hy hτ

/-- With score atoms, draw the fresh tie coordinate in the base proposal. The
pointwise geometry is still computed from the two physical axes. -/
theorem truncated_score (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C)
    (hpos : 0 < (prior[|A] {a | 0 < L a}).toReal) (hm : 0 < m) :
    let π := prior[|A]
    let _ : IsProbabilityMeasure π := truncated_probability ha
    let z := RandomRank.rank π L
    let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
    ∃ D : Lift (Plateau.witness m hm) (π.prod unitDraw) z
        (Gate.base hm (fun _ => Kernel.const _ (π.prod unitDraw))),
      let X := (measurable_fst (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      let Y := (measurable_snd (β := ℝ) (α := ℝ)).comp (measurable_fst (β := ℝ))
      D.MeanInference (fun p => L p.1) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), (D.screened G).VectorComparison (fun p => L p.1)
        (matrixFit z D.base_rank X Y hτ)
        (matrixClock (π.prod unitDraw) z (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ) := by
  intro π hπ z G
  obtain ⟨D,h⟩ := Hard.scoreCLT π hL h0 hb hpos hm
  refine ⟨D,?_⟩
  intro X Y
  have hB : 0 < (prior.real A)⁻¹ * 64 := by positivity
  have hv : Averaged G (fun _ => π.prod unitDraw) ((prior.real A)⁻¹ * 64) :=
    (truncated_averaged hA ha).pull measurable_fst (fun _ => measurePreserving_fst.map_eq)
  obtain ⟨hx,hy⟩ := truncated_coordinates hA ha
  exact ⟨h,fun {_} hτ => h.compare_matrix G hB (fun _ => hv) X Y
    (hx.comp_measurePreserving measurePreserving_fst)
    (hy.comp_measurePreserving measurePreserving_fst) hτ⟩

end ParticleReview.Hard
