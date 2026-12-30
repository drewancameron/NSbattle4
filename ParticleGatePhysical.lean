module

public import ParticleGatePlane
public import ParticleGateExamples
public import ParticleGateDiffuse

/-! # The same physical ellipsoid in the separation and inference theorems

At every population size with at least two survivors the initial fit
almost surely escapes any prescribed finite proposal menu. The fitting
coordinates and the jump coordinates are the two original coordinates
of the point on the square. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.CurvedRidge
open Menu Gate
variable {m n : ℕ} {τ : ℝ}

theorem ball_not_finite (hτ : 0 < τ) (hn : 0 < n) {ι : Type*} [Fintype ι]
    (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)) :
    ∀ᵐ X ∂Measure.pi (fun _ : Label n => prior), ∀ o : OrderCode n,
      ¬ PlaneRepresented K ((physicalBallFit hτ).c n 0 X o) := by
  have hu : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) prior unitDraw :=
    measurePreserving_fst
  let : NullSingletonClass (prior.map (Prod.fst : ℝ × ℝ → ℝ)) := by
    rw [hu.map_eq,unitDraw]
    infer_instance
  have h := Gate.shape_avoids (π := prior) measurable_fst Prod.snd hτ hn
    (plane_possible_finite K).countable
  exact h.mono fun _ hX => hX (RandomRank.scoreRank prior score)

/-- The simulator is chosen before the regularizer, thresholds and menu.
The draw identity is pointwise. Separation allows prior-null exceptions
in the seed and weights chosen after observing the whole cloud and order. -/
theorem physical_ellipsoid (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
        (Gate.base hm (ballBase m)),
      (∀ (p : Shape) (j : Fin m) (a : ℝ × ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          (((D.gated ballGate).presentation p).draw j a) = planeMove p a) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ),
        (D.gated ballGate).VectorComparison score (physicalBallFit hτ) (physicalBallClock hτ) ∧
        (∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ : ℝ, 0 < δ ∧
          (D.gated ballGate).VectorStopped score (physicalBallClock hτ) δ (bandTime w)) ∧
        ∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι] (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)),
          ∀ᵐ X ∂Measure.pi (fun _ : Label n => prior), ∀ o : OrderCode n,
            ¬ PlaneRepresented K ((physicalBallFit hτ).c n 0 X o) := by
  obtain ⟨D,h⟩ := physical_ball hm
  refine ⟨D,fun p j a => (D.gated ballGate).draw_law p j a,fun {_} hτ => ?_⟩
  exact ⟨(h hτ).1,(h hτ).2,fun {_} hn {_} _ K => ball_not_finite hτ hn K⟩


/-- The actual first-event fit under the native stream law avoids even
a prescribed countable collection of finite menus. The menu and weights
may be selected after seeing the cloud and the fresh deletion order. -/
theorem first_attempt_not_mixture {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))) (hτ : 0 < τ) (hn : 0 < n)
    {ι : ℕ → Type*} [∀ l, Fintype (ι l)]
    (K : ∀ l, ι l → Kernel (ℝ × ℝ) (ℝ × ℝ)) :
    ∀ᵐ ζ ∂targetLaw (Plateau.witness m hm) prior n, ∀ l (j : Fin m),
      let p := (D.gated ballGate).nextVector (physicalBallFit hτ) n ζ 0
      ¬ ∃ w : ι l → ENNReal, ∀ᵐ a ∂prior,
        D.gateKernel ballGate p j a = ∑ i, w i • K l i a := by
  have hp : MeasurePreserving Prod.fst (targetLaw (Plateau.witness m hm) prior n)
      (Measure.pi (fun _ : Label n => prior)) := measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun l => ball_not_finite hτ hn (K l))] with ζ hζ
  exact fun l _ => hζ l (ζ.2 0).1

end ParticleReview.CurvedRidge
