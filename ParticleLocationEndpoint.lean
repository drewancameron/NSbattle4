module

public import ParticleLocationSquare
import ParticleRandomRankEvidence

/-! # Reports in physical coordinates for scores with atoms

After the conditional prior is fixed, one simulator works for every
positive tolerance. The tie coordinate enters the rank but neither
the two fitted coordinates nor the reported mark. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu

theorem Simulation.physical_reports {d : ℕ} {M : Model d}
    {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} [IsProbabilityMeasure π] {F : Family E π} {L u : E → ℝ}
    {δ t : ℝ} {i : ℝ → Gate.Shape} {C : Selector (E × ℝ) Gate.Shape}
    (S : Simulation M (RandomRank.rank π L) F.carried)
    (hL : Measurable L) (stop : S.Stopped (fun x => L x.1) δ t C i)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    S.Reports (fun x => L x.1) (u ∘ Prod.fst) C i δ t (∫ x, u x ∂π)
      ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) := by
  obtain ⟨U,hU⟩ := bu
  rw [← RandomRank.payoff_integral π hu,
    ← RandomRank.payoff_integral π (g := fun a => L a * u a) (hL.mul hu),
    ← RandomRank.payoff_integral π hL]
  exact stop.2 (hu.comp measurable_fst) ⟨U,fun x => hU x.1⟩

theorem truncated_reports {A : Set (ℝ × ℝ)} {L : ℝ × ℝ → ℝ} {m : ℕ}
    (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hpos : 0 < (restricted A {x | 0 < L x}).toReal) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let z := RandomRank.rank π L
    let f := fun x : (ℝ × ℝ) × ℝ => L x.1
    ∃ S : Simulation (Plateau.witness m hm) z (ellipse hA ha).carried,
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0,
        let X : Measurable (fun a : (ℝ × ℝ) × ℝ => a.1.1) := measurable_fst.fst
        let Y : Measurable (fun a : (ℝ × ℝ) × ℝ => a.1.2) := measurable_fst.snd
        let law := fun (C : Selector ((ℝ × ℝ) × ℝ) Gate.Shape) (i : ℝ → Gate.Shape) =>
          S.lift.VectorStopped f i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
            (∃ U : ℝ, ∀ a, |u a| ≤ U) → S.Reports f (u ∘ Prod.fst) C i δ t
              (∫ a, u a ∂π) ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π))
        law (Gate.rawFit z S.hz X Y) (Gate.value (π.prod unitDraw) z
          (Mix.Covariance.features (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst)) Gate.rawShape) ∧
        ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z S.hz X Y hτ)
          (Gate.matrixClock (π.prod unitDraw) z (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) hτ) := by
  intro π hπ z f
  obtain ⟨S,_,_,hh⟩ := truncated_score hA ha hL h0 hb hpos hm
  refine ⟨S,?_⟩
  intro δ hδ
  obtain ⟨t,ht,all⟩ := hh hδ
  refine ⟨t,ht,?_⟩
  intro X Y law
  obtain ⟨bx,by'⟩ := Hard.truncated_coordinates hA ha
  obtain ⟨raw,reg⟩ := all X Y (bx.comp_measurePreserving (measurePreserving_fst (ν := unitDraw)))
    (by'.comp_measurePreserving (measurePreserving_fst (ν := unitDraw)))
  exact ⟨⟨raw.1,fun {_} hu bu => S.physical_reports hL raw hu bu⟩,
    fun {_} hτ => ⟨(reg hτ).1,fun {_} hu bu => S.physical_reports hL (reg hτ) hu bu⟩⟩

end ParticleReview.Location
