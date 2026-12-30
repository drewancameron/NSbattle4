module

public import ParticleGateCloud
public import ParticleGateInference
public import ParticleGateExamples

/-! # Stopped inference beyond every finite proposal menu

A single base simulator gives the fitted comparison at all population
sizes. At N = 3 its fitted attempted kernel almost surely escapes each
fixed finite cone. Equality would already fail as a function of the
seed modulo prior-null sets. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Gate.Supports
open Menu
variable {m : ℕ} {τ : ℝ} {L : ℝ → ℝ}

def selector (hL : Measurable L) (hτ : 0 < τ) : Selector ℝ Shape :=
  matrixFit _ (RandomRank.measurable_scoreRank unitDraw hL) measurable_x
    (measurable_const (a := (0:ℝ))) hτ

def reference (L : ℝ → ℝ) (hτ : 0 < τ) : ℝ → Shape :=
  matrixClock unitDraw (RandomRank.scoreRank unitDraw L) x (fun _ => 0) hτ

/-- Use the same attempted move in the separation theorem and the CLT.
The menu is fixed before sampling the three labels. Its coefficients
may still depend arbitrarily on those labels and the deletion order. -/
theorem physical (hL : Measurable L) [NullSingletonClass (unitDraw.map L)]
    (h0 : ∀ a, 0 ≤ L a) (hb : ∃ B : ℝ, ∀ a, |L a| ≤ B) (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw L)
        (Gate.base hm (TwinPeaks.halfSteps m)),
      (∀ (p : Shape) (j : Fin m) (a : ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          (((D.gated filterFamily).presentation p).draw j a) = move p a) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ),
        (D.gated filterFamily).VectorComparison L (selector hL hτ) (reference L hτ) ∧
        ∀ {ι : Type} [Fintype ι] (K : ι → Kernel ℝ ℝ),
          ∀ᵐ X ∂Measure.pi (fun _ : Label 1 => unitDraw), ∀ o : OrderCode 1,
            ¬ Represented K ((selector hL hτ).c 1 0 X o) := by
  obtain ⟨D,h⟩ := Gate.atomlessCLT unitDraw hL h0 hb hm (TwinPeaks.halfSteps m)
    (fun _ => by unfold TwinPeaks.halfSteps; infer_instance) (fun _ => intervalWalk_reversible _)
  refine ⟨D,fun p j a => (D.gated filterFamily).draw_law p j a,fun {_} hτ => ⟨?_,?_⟩⟩
  · exact h.compare_ball measurable_x (measurable_const (a := (0:ℝ))) memLp_x
      (memLp_const _) hτ
  · intro ι _ K
    exact (no_cloud_mixture hτ K).mono fun _ hX => hX (RandomRank.scoreRank unitDraw L)

end ParticleReview.Gate.Supports
