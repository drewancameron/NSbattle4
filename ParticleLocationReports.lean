module

public import ParticleLocationInference

/-! # Common stopped reports for normalized densities

Fix one simulation. Each positive tolerance selects one crossing
before the choice of fitting coordinates, ridge and bounded report.
Variances may depend on all of these choices. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Location.Simulation
open Menu Gate Mix.Covariance
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {π : Measure E} [IsProbabilityMeasure π] {F : Family E π} {z L u : E → ℝ}
    {δ t : ℝ} {i : ℝ → Gate.Shape} {C : Selector E Gate.Shape}
    (S : Simulation M z F)

/-- Each rule uses its own first hit. A deadline may grow without bound. -/
def Reports (L u : E → ℝ) (C : Selector E Gate.Shape) (i : ℝ → Gate.Shape)
    (δ t α β : ℝ) : Prop :=
  ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ A, A = C ∨ A = clock E i →
    let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
      Mix.Report (targetLaw M π) (fun n ζ => S.lift.targetTotal A n ζ (J n ζ) u) α V ∧
      Mix.Report (targetLaw M π) (fun n ζ => S.lift.targetPosterior A L u n ζ (J n ζ)) β W
    R (S.lift.targetIndex A L δ) ∧
    ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
      R (fun n => S.lift.deadlineIndex A L δ (b n) n)

theorem reports (stop : S.lift.VectorStopped L i δ t)
    (hf : S.lift.TracksVector C i) (hr : S.lift.TracksVector (clock E i) i)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    S.Reports L u C i δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨V,hV,tot⟩ := stop.total_deadline hL h0 hB hδ hu bu
  obtain ⟨W,hW,post⟩ := stop.posterior_deadline hL h0 hB hδ hu bu
  refine ⟨V,W,hV,hW,fun A hA => ?_⟩
  have ht : S.lift.TracksVector A i := by
    rcases hA with rfl | rfl
    · exact hf
    · exact hr
  exact ⟨⟨(tot A ht).1,(post A ht).1⟩,fun b h => ⟨(tot A ht).2 b h,(post A ht).2 b h⟩⟩

/-- Package the actual selector, deterministic reference and reported centres. -/
def Stopped (L : E → ℝ) (δ t : ℝ) (C : Selector E Gate.Shape) (i : ℝ → Gate.Shape) : Prop :=
  S.lift.VectorStopped L i δ t ∧ ∀ {u : E → ℝ}, Measurable u →
    (∃ U : ℝ, ∀ x, |u x| ≤ U) →
    S.Reports L u C i δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π))

def Fits (L : E → ℝ) (δ t : ℝ) : Prop :=
  ∀ {x y : E → ℝ} (hx : Measurable x) (hy : Measurable y), MemLp x 2 π → MemLp y 2 π →
    S.Stopped L δ t (Gate.rawFit z S.hz hx hy) (value π z (features x y) rawShape) ∧
    ∀ {τ : ℝ} (hτ : 0 < τ),
      S.Stopped L δ t (matrixFit z S.hz hx hy hτ) (matrixClock π z x y hτ)

theorem fits_at (h : S.lift.VectorInference L)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hδ : 0 < δ) (ht : 0 ≤ t) (he : gapCentre π z L δ t = 0) : S.Fits L δ t := by
  have both (C : Selector E Gate.Shape) (i : ℝ → Gate.Shape)
      (hs : ∃ s, S.lift.VectorStopped L i δ s) (hf : S.lift.TracksVector C i)
      (hr : S.lift.TracksVector (clock E i) i) : S.Stopped L δ t C i := by
    obtain ⟨_,stop⟩ := hs
    have st := stop.at_crossing ht he
    exact ⟨st,fun {_} hu bu => S.reports st hf hr hL h0 hb hδ hu bu⟩
  intro x y hx hy bx by'
  have raw := S.compare_raw h hx hy bx by'
  refine ⟨both _ _ (raw.stopped hδ) raw.fitted raw.reference,?_⟩
  intro τ hτ
  have reg := S.compare_matrix h hx hy bx by' hτ
  exact both _ _ (reg.stopped hδ) reg.fitted reg.reference

theorem fits (h : S.lift.VectorInference L)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hδ : 0 < δ) : ∃ t > 0, S.Fits L δ t := by
  obtain ⟨t,stop⟩ := Menu.Lift.VectorInference.continuous h
    (i := fun _ => rawShape (fun _ => 0)) continuous_const hδ
  exact ⟨t,stop.positive,S.fits_at h hL h0 hb hδ stop.positive.le stop.crossing⟩

end ParticleReview.Location.Simulation
