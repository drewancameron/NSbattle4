module

public import ParticleLocationSequence
public import ParticleLocationTransfer

/-! # Stopped reports using only direct draws

The laws in DirectReports refer to the physical initial cloud, orders,
parent slots and direct proposal noise. No auxiliary encoding or choice
of simulator occurs in the definition. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Location
open Menu
variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

def DirectReports (M : Model d) (π : Measure E) [IsProbabilityMeasure π]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : E → ℝ) (f : Gate.Shape → E → Ω → E)
    (L u : E → ℝ) (C : Selector E Gate.Shape) (i : ℝ → Gate.Shape) (δ t α β : ℝ) : Prop :=
  ∃ V W : ℝ, 0 ≤ V ∧ 0 ≤ W ∧ ∀ A, A = C ∨ A = clock E i →
    let P := directHistory M z f A
    let R := fun J : ∀ n, History E n → ℕ =>
      Mix.Report (directLaw M π μ)
        (fun n ζ => History.total z u n (J n (P n ζ)) (P n ζ)) α V ∧
      Mix.Report (directLaw M π μ)
        (fun n ζ => History.posterior z L u n (J n (P n ζ)) (P n ζ)) β W
    R (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
      R (fun n => History.deadline z L δ (b n) n)

variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ}
    {F : Family E π} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Gate.Shape → E → Ω → E} {δ t α β : ℝ}
    {C : Selector E Gate.Shape} {i : ℝ → Gate.Shape}

theorem direct_reports {S : Simulation M z F} (h : Implements F μ f)
    (hL : Measurable L) (hu : Measurable u) (hs : S.Reports L u C i δ t α β) :
    DirectReports M π μ z f L u C i δ t α β := by
  obtain ⟨V,W,hV,hW,both⟩ := hs
  refine ⟨V,W,hV,hW,?_⟩
  intro A hA P R
  have he := history_law S.lift A h
  have hm := measurable_directHistory S.lift A h
  have transfer (J : ∀ n, History E n → ℕ) (hJ : ∀ n, Measurable (J n))
      (h₁ : Mix.Report (targetLaw M π)
        (fun n ζ => History.total z u n (J n (nativeHistory S.lift A n ζ))
          (nativeHistory S.lift A n ζ)) α V)
      (h₂ : Mix.Report (targetLaw M π)
        (fun n ζ => History.posterior z L u n (J n (nativeHistory S.lift A n ζ))
          (nativeHistory S.lift A n ζ)) β W) : R J :=
    ⟨report_of_history he hm
        (R := fun n ζ => History.total z u n (J n ζ) ζ)
        (fun n => History.measurable_total_index S.hz hu (hJ n)) (fun _ _ => rfl) h₁,
      report_of_history he hm
        (R := fun n ζ => History.posterior z L u n (J n ζ) ζ)
        (fun n => History.measurable_posterior_index S.hz hL hu (hJ n)) (fun _ _ => rfl) h₂⟩
  obtain ⟨hs',hd⟩ := both A hA
  exact ⟨transfer _ (History.measurable_index S.hz hL δ) hs'.1 hs'.2,
    fun b hb => transfer _ (fun n => History.measurable_deadline S.hz hL δ (b n) n)
      (hd b hb).1 (hd b hb).2⟩

/-- The features x, y and mark u are fixed before taking the population
limit. The same t works for all of them and every fixed positive ridge. -/
def DirectFits (M : Model d) (π : Measure E) [IsProbabilityMeasure π]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : E → ℝ) (hz : Measurable z)
    (f : Gate.Shape → E → Ω → E) (L : E → ℝ) (δ t : ℝ) : Prop :=
  ∀ {x y : E → ℝ} (hx : Measurable x) (hy : Measurable y), MemLp x 2 π → MemLp y 2 π →
    ∀ {u : E → ℝ}, Measurable u → (∃ U : ℝ, ∀ a, |u a| ≤ U) →
      let law := fun C i => DirectReports M π μ z f L u C i δ t
        (∫ a, u a ∂π) ((∫ a, L a * u a ∂π) / (∫ a, L a ∂π))
      law (Gate.rawFit z hz hx hy) (Gate.value π z (Mix.Covariance.features x y) Gate.rawShape) ∧
      ∀ {τ : ℝ} (hτ : 0 < τ),
        law (Gate.matrixFit z hz hx hy hτ) (Gate.matrixClock π z x y hτ)

theorem direct_fits {S : Simulation M z F} (h : Implements F μ f)
    (hL : Measurable L) (hs : S.Fits L δ t) : DirectFits M π μ z S.hz f L δ t := by
  intro x y hx hy bx by' u hu bu
  obtain ⟨raw,reg⟩ := hs hx hy bx by'
  exact ⟨direct_reports h hL hu (raw.2 hu bu),
    fun {_} hτ => direct_reports h hL hu ((reg hτ).2 hu bu)⟩

end ParticleReview.Location
