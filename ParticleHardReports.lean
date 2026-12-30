module

public import ParticleHardSquare

/-! # Reports for hard proposals at positive tolerance

Both algorithms use their own first hits. The same variance for each
bounded mark works for the fitted and reference rules and all deadlines
eventually beyond the crossing by a fixed positive margin. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ}
    {K : Unit → Fin M.T → Kernel E E} {D : Lift M π z K}
    {G : Gate.Screen E r} {i : ℝ → Fin r → Mix.Weight} {C : Selector E (Fin r → Mix.Weight)}
    {B δ t : ℝ}

theorem Projects.reports (hd : D.Projects) (hB : 0 < B)
    (ha : ∀ j, Hard.Averaged G (K () j) B)
    (stop : (D.screened G).VectorStopped L i δ t)
    (hf : (D.screened G).TracksVector C i)
    (hr : (D.screened G).TracksVector (clock E i) i)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ U : ℝ, ∀ x, |L x| ≤ U)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    let H := D.screened G
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ A, A = C ∨ A = clock E i →
      let report := fun J : ∀ n, TargetNoise M E n → ℕ =>
        Mix.Report (targetLaw M π) (fun n ζ => H.targetTotal A n ζ (J n ζ) u) (∫ a, u a ∂π) V ∧
        Mix.Report (targetLaw M π) (fun n ζ => H.targetPosterior A L u n ζ (J n ζ))
          ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π)) W
      report (H.targetIndex A L δ) ∧
      ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
        report (fun n => H.deadlineIndex A L δ (b n) n) := by
  intro H
  let := D.averagedFamily G hd hB ha
  obtain ⟨U,hU⟩ := hb
  obtain ⟨V,hV,tot⟩ := stop.total_deadline hL h0 hU hδ hu bu
  obtain ⟨W,hW,post⟩ := stop.posterior_deadline hL h0 hU hδ hu bu
  refine ⟨V,W,hV,hW,fun A hA => ?_⟩
  have ht : (D.screened G).TracksVector A i := by
    rcases hA with rfl | rfl
    · exact hf
    · exact hr
  exact ⟨⟨(tot A ht).1,(post A ht).1⟩, fun b h => ⟨(tot A ht).2 b h,(post A ht).2 b h⟩⟩

end ParticleReview.Menu.Lift

namespace ParticleReview.CurvedRidge
open Hard Menu
variable {m : ℕ} {hm : 0 < m} {τ δ t : ℝ} {u : ℝ × ℝ → ℝ}

/-- Both physical axes enter the covariance and the displacement test. -/
theorem hard_reports
    {D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
        (Gate.base hm (ballBase m))} (h : D.MeanInference score) (hτ : 0 < τ)
    (stop : (D.screened ellipsoid).VectorStopped score (physicalBallClock hτ) δ t)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    let H := D.screened ellipsoid
    ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧
      ∀ A, A = physicalBallFit hτ ∨ A = clock (ℝ × ℝ) (physicalBallClock hτ) →
      let μ := targetLaw (Plateau.witness m hm) prior
      let report := fun J : ∀ n, TargetNoise (Plateau.witness m hm) (ℝ × ℝ) n → ℕ =>
        Mix.Report μ (fun n ζ => H.targetTotal A n ζ (J n ζ) u) (∫ a, u a ∂prior) V ∧
        Mix.Report μ (fun n ζ => H.targetPosterior A score u n ζ (J n ζ))
          ((∫ a, score a * u a ∂prior) / (∫ a, score a ∂prior)) W
      report (H.targetIndex A score δ) ∧
      ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
        report (fun n => H.deadlineIndex A score δ (b n) n) := by
  have comp := h.compare_matrix ellipsoid (B := 64) (by norm_num) (fun _ => ellipsoid_averaged)
    measurable_fst measurable_snd physical_coordinates_L2.1 physical_coordinates_L2.2 hτ
  exact h.projects.reports (B := 64) (by norm_num) (fun _ => ellipsoid_averaged) stop
    comp.fitted comp.reference measurable_score (fun a => (score_pos a).le) score_bound hδ hu bu

end ParticleReview.CurvedRidge
