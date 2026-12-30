module

public import ParticleSliceEndpoint
public import ParticleSliceFinite

/-! # Physical scores and posterior reports for exact redraws -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview
namespace Slice
open Pool Menu
variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : X → ℝ} {F : ℝ → X × ℝ → Ω → X × ℝ} {δ : ℝ}

/-- One crossing precedes all bounded physical marks. -/
theorem Inference.physical
    (h : Inference (π.prod unitDraw) μ (RandomRank.rank π L) F (L ∘ Prod.fst))
    (hδ : 0 < δ) :
    let z := RandomRank.rank π L
    ∃ t, DirectStop (π.prod unitDraw) μ z F (L ∘ Prod.fst) δ t ∧
      ∀ {u : X → ℝ}, Measurable u → (∃ U : ℝ, ∀ x, |u x| ≤ U) →
        ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
          DirectReports (π.prod unitDraw) μ z F (L ∘ Prod.fst)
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

variable [StandardBorelSpace X]

theorem atomless (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) [NullSingletonClass (π.map L)] (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) :
    Full π (RandomRank.scoreRank π L) L 1 := by
  have hn : ∀ᵐ y ∂π.map L, y ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hz : ∀ᵐ x ∂π, 0 < L x := by
    filter_upwards [ae_of_ae_map hL.aemeasurable hn] with x hx
    exact lt_of_le_of_ne (h0 x) (Ne.symm hx)
  have ha : (π {x | 0 < L x}).toReal = 1 := by
    rw [(mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hL)).mp hz, ENNReal.toReal_one]
  have hs := positive_scoreRank_iff π hL h0
  rw [ha] at hs
  exact ranked (RandomRank.measurable_scoreRank π hL) (RandomRank.scoreRank_preserving π hL).map_eq
    hL h0 hb zero_lt_one le_rfl hs

theorem score (π : Measure X) [IsProbabilityMeasure π]
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) :
    Full (π.prod unitDraw) (RandomRank.rank π L) (L ∘ Prod.fst) (π {x | 0 < L x}).toReal := by
  obtain ⟨B,hb⟩ := hb
  exact ranked (RandomRank.measurable_rank π hL) (RandomRank.map_rank π hL)
    (hL.comp measurable_fst) (fun _ => h0 _) ⟨B,fun _ => hb _⟩ ha measureReal_le_one
    (positive_rank_iff π hL h0)

end Slice

theorem TwinPeaks.slice :
    Slice.Full unitDraw (RandomRank.scoreRank unitDraw TwinPeaks.score) TwinPeaks.score 1 :=
  Slice.atomless unitDraw TwinPeaks.measurable_score (fun x => (TwinPeaks.score_pos x).le)
    TwinPeaks.score_bound

end ParticleReview
