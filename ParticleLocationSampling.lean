module

public import ParticleLocationStops

/-! # Inference from independent physical disc draws

All statements concern direct updates, with the fitted matrix frozen
during each walk and a new deletion order at the next event. The
crossing and the reports use the same restricted prior. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open Menu CurvedRidge
variable {A : Set (ℝ × ℝ)} {m : ℕ} {L : ℝ × ℝ → ℝ}
    (o : Orientation) (hA : MeasurableSet A) (ha : 0 < prior.real A)

include hA

/-- Curved bands and all fixed tolerances, with the same direct update. -/
theorem sample_band (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let _ := disc_probability
    let z := RandomRank.scoreRank π score
    let stop := DirectStop (Plateau.witness m hm) π (volume[|disc]) z
      (fun p => propose A (o.index p)) score
    let H := DirectFits (Plateau.witness m hm) π (volume[|disc]) z
      (RandomRank.measurable_scoreRank π measurable_score) (fun p => propose A (o.index p)) score
    (∀ {δ : ℝ}, 0 < δ → ∃ t > 0, stop δ t ∧ H δ t) ∧
    ∀ w : ℝ, 0 < π.real (band w) → π.real (band w) < 1 → ∃ δ > 0,
      stop δ (-Real.log (π.real (band w))) ∧
      H δ (-Real.log (π.real (band w))) ∧
      (∀ᵐ x ∂π, z x < r (-Real.log (π.real (band w))) ↔ x ∈ band w) := by
  intro π hπ hd z stop H
  obtain ⟨S,_,_,all,levels⟩ := disc_band o hA ha hm
  constructor
  · intro δ hδ
    obtain ⟨t,ht,h⟩ := all hδ
    obtain ⟨bx,by'⟩ := Hard.truncated_coordinates hA ha
    exact ⟨t,ht,direct_stop (o.implements hA ha) measurable_score
      (h measurable_fst measurable_snd bx by').1.1,
      direct_fits (o.implements hA ha) measurable_score h⟩
  · intro w hw hu
    obtain ⟨δ,hδ,h,hr⟩ := levels w hw hu
    obtain ⟨bx,by'⟩ := Hard.truncated_coordinates hA ha
    exact ⟨δ,hδ,direct_stop (o.implements hA ha) measurable_score
      (h measurable_fst measurable_snd bx by').1.1,
      direct_fits (o.implements hA ha) measurable_score h,hr⟩

/-- Physical features and reports ignore the tie coordinate. Its new
value is kept only when both the support and strict rank tests pass. -/
theorem sample_score (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) (hpos : 0 < (restricted A {x | 0 < L x}).toReal)
    (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let _ := disc_probability
    let z := RandomRank.rank π L
    let hz := RandomRank.measurable_rank π hL
    let ν := π.prod unitDraw
    ∀ {δ : ℝ}, 0 < δ → ∃ t > 0,
      DirectStop (Plateau.witness m hm) ν ((volume[|disc]).prod unitDraw) z
        (fun p => proposePair A (o.index p)) (fun a => L a.1) δ t ∧
      ∀ {x y : ℝ × ℝ → ℝ} (hx : Measurable x) (hy : Measurable y),
        MemLp x 2 π → MemLp y 2 π →
        ∀ {u : ℝ × ℝ → ℝ}, Measurable u → (∃ U : ℝ, ∀ a, |u a| ≤ U) →
          let X := hx.comp (measurable_fst (β := ℝ))
          let Y := hy.comp (measurable_fst (β := ℝ))
          let law := fun C i => DirectReports (Plateau.witness m hm) ν
            ((volume[|disc]).prod unitDraw) z (fun p => proposePair A (o.index p))
            (fun a => L a.1) (u ∘ Prod.fst) C i δ t
            (∫ a, u a ∂π) ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π))
          law (Gate.rawFit z hz X Y) (Gate.value ν z
            (Mix.Covariance.features (x ∘ Prod.fst) (y ∘ Prod.fst)) Gate.rawShape) ∧
          ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z hz X Y hτ)
            (Gate.matrixClock ν z (x ∘ Prod.fst) (y ∘ Prod.fst) hτ) := by
  intro π hπ hd z hz ν δ hδ
  obtain ⟨S,_,_,all⟩ := disc_score o hA ha hL h0 hb hpos hm
  obtain ⟨t,ht,h⟩ := all hδ
  have hπ' := o.implements_pair hA ha
  have proj := measurePreserving_fst (μ := π) (ν := unitDraw)
  obtain ⟨bx,by'⟩ := Hard.truncated_coordinates hA ha
  have st := (h measurable_fst.fst measurable_fst.snd
    (bx.comp_measurePreserving proj) (by'.comp_measurePreserving proj)).1
  refine ⟨t,ht,direct_stop hπ' (hL.comp measurable_fst) st.1,?_⟩
  intro x y hx hy bx by' u hu bu X Y law
  obtain ⟨raw,reg⟩ := h X Y (bx.comp_measurePreserving proj) (by'.comp_measurePreserving proj)
  exact ⟨direct_reports hπ' (hL.comp measurable_fst) (hu.comp measurable_fst)
      (S.physical_reports hL raw hu bu),
    fun {_} hτ => direct_reports hπ' (hL.comp measurable_fst) (hu.comp measurable_fst)
      (S.physical_reports hL (reg hτ) hu bu)⟩

end ParticleReview.Location
