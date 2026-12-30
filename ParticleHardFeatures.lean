module

public import ParticleHardDensity
import ParticleRandomRankEvidence

/-! # One crossing for all square-integrable physical features

The independent redraw, carried rank and strict displacement gate are
fixed before choosing which features enter the covariance. No moment of
the physical point itself is required when using bounded features. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Hard
open Menu CurvedRidge
variable {m : ℕ} {L : ℝ × ℝ → ℝ}

/-- One simulator and one crossing per tolerance. Raw and regularised
fits have separate variances. The fit and its own clock share theirs. -/
def ScoreLaws (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (L : ℝ × ℝ → ℝ) (hm : 0 < m) : Prop :=
  let z := RandomRank.rank π L
  ∃ D : Lift (Plateau.witness m hm) (π.prod unitDraw) z
      (Gate.base hm (fun _ => Kernel.const _ (π.prod unitDraw))),
    ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, ∀ {x y : ℝ × ℝ → ℝ} (hx : Measurable x) (hy : Measurable y),
    MemLp x 2 π → MemLp y 2 π →
    let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
    let H := D.screened G
    let X := hx.comp (measurable_fst (β := ℝ))
    let Y := hy.comp (measurable_fst (β := ℝ))
    let f := fun p : (ℝ × ℝ) × ℝ => L p.1
    let law := fun (C : Selector ((ℝ × ℝ) × ℝ) Gate.Shape) (i : ℝ → Gate.Shape) =>
      H.VectorStopped f i δ t ∧ ∀ {u : ℝ × ℝ → ℝ}, Measurable u →
      (∃ U : ℝ, ∀ a, |u a| ≤ U) →
      ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ S, S = C ∨ S = clock ((ℝ × ℝ) × ℝ) i →
        let μ := targetLaw (Plateau.witness m hm) (π.prod unitDraw)
        let R := fun J : ∀ n, TargetNoise (Plateau.witness m hm) ((ℝ × ℝ) × ℝ) n → ℕ =>
          Mix.Report μ (fun n ζ => H.targetTotal S n ζ (J n ζ) (u ∘ Prod.fst))
            (∫ a, u a ∂π) V ∧
          Mix.Report μ (fun n ζ => H.targetPosterior S f (u ∘ Prod.fst) n ζ (J n ζ))
            ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
        R (H.targetIndex S f δ) ∧
        ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
          R (fun n => H.deadlineIndex S f δ (b n) n)
    law (Gate.rawFit z D.base_rank X Y)
        (Gate.value (π.prod unitDraw) z
          (Mix.Covariance.features (x ∘ Prod.fst) (y ∘ Prod.fst)) Gate.rawShape) ∧
    ∀ {τ : ℝ} (hτ : 0 < τ), law (Gate.matrixFit z D.base_rank X Y hτ)
        (Gate.matrixClock (π.prod unitDraw) z (x ∘ Prod.fst) (y ∘ Prod.fst) hτ)

variable (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]

theorem score_reports {B : ℝ} (hB : 0 < B) (hg : Averaged ellipsoid (fun _ => π) B)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C)
    (ha : 0 < (π {a | 0 < L a}).toReal) (hm : 0 < m) : ScoreLaws π L hm := by
  obtain ⟨D,h⟩ := Hard.scoreCLT π hL h0 hb ha hm
  let G := ellipsoid.pull (Prod.fst (β := ℝ)) measurable_fst
  have hG : Averaged G (fun _ => π.prod unitDraw) B :=
    hg.pull measurable_fst (fun _ => measurePreserving_fst.map_eq)
  refine ⟨D,?_⟩
  intro δ hδ
  obtain ⟨t,base⟩ := Menu.Lift.VectorInference.continuous (h.inference G hB (fun _ => hG))
    (i := fun _ => Gate.rawShape (fun _ => 0)) continuous_const hδ
  refine ⟨t,base.positive,?_⟩
  intro x y hx hy bx by' _ H X Y f law
  have both (C : Selector ((ℝ × ℝ) × ℝ) Gate.Shape) (i : ℝ → Gate.Shape)
      (hs : ∃ s, H.VectorStopped f i δ s)
      (hf : H.TracksVector C i) (hr : H.TracksVector (clock _ i) i) : law C i := by
    obtain ⟨_,stop⟩ := hs
    have hs' := stop.at_crossing base.positive.le base.crossing
    refine ⟨hs',?_⟩
    intro u hu bu
    obtain ⟨F,hF⟩ := hb
    obtain ⟨U,hU⟩ := bu
    rw [← RandomRank.payoff_integral π hu,
        ← RandomRank.payoff_integral π (g := fun a => L a * u a) (hL.mul hu),
        ← RandomRank.payoff_integral π hL]
    exact h.projects.reports hB (fun _ => hG) hs' hf hr
      (hL.comp measurable_fst) (fun a => h0 a.1) ⟨F,fun a => hF a.1⟩
      hδ (hu.comp measurable_fst) ⟨U,fun a => hU a.1⟩
  have ax := bx.comp_measurePreserving (measurePreserving_fst (ν := unitDraw))
  have ay := by'.comp_measurePreserving (measurePreserving_fst (ν := unitDraw))
  have raw := h.compare_raw G hB (fun _ => hG) X Y ax ay
  refine ⟨both _ _ (raw.stopped hδ) raw.fitted raw.reference,?_⟩
  intro τ hτ
  have reg := h.compare_matrix G hB (fun _ => hG) X Y ax ay hτ
  exact both _ _ (reg.stopped hδ) reg.fitted reg.reference

/-- A plane density bounded above by C suffices, with no support restriction. -/
theorem density_reports {C : ℝ} (hc : 0 < C) (hd : π ≤ ENNReal.ofReal C • volume)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∃ F : ℝ, ∀ a, |L a| ≤ F)
    (ha : 0 < (π {a | 0 < L a}).toReal) (hm : 0 < m) : ScoreLaws π L hm :=
  score_reports π (B := C * 64) (by positivity)
    (volume_averaged hc.le fun _ V _ _ => hd V) hL h0 hb ha hm

/-- Raw and regularised covariance on any measurable truncation of the square. -/
theorem conditional_laws {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ a, 0 ≤ L a) (hb : ∃ C : ℝ, ∀ a, |L a| ≤ C)
    (hpos : 0 < (prior[|A] {a | 0 < L a}).toReal) (hm : 0 < m) :
    let _ : IsProbabilityMeasure prior[|A] := truncated_probability ha
    ScoreLaws prior[|A] L hm := by
  intro hπ
  exact score_reports _ (B := (prior.real A)⁻¹ * 64) (by positivity)
    (truncated_averaged hA ha) hL h0 hb hpos hm

end ParticleReview.Hard
