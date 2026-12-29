module

public import ParticleAdaptiveLocalization
public import SourceRateLimits

/-! # Target A. Passing the localized source bound to the row limit

Fix a positive deterministic radius first. Its exceptional probability and
the finite-row cost vanish when the physical population tends to infinity.
The remaining bound can be made arbitrarily small by the choice of radius. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview

theorem adaptiveLocalization_rate {d : ℕ} (M : Model d)
    (X : ∀ n, Noise M.toSamplerData n → ℝ)
    (hm : ∀ n, MemLp (X n) 4 (runLaw M.toSamplerData n))
    {C : ℝ} (hb : ∀ n, lpNorm (X n) 4 (runLaw M.toSamplerData n) ≤ C)
    {B : ℝ} (hloc : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Y : ∀ n, Noise M.toSamplerData n → ℝ,
      (∀ n, MemLp (Y n) 2 (runLaw M.toSamplerData n) ∧
        lpNorm (Y n) 2 (runLaw M.toSamplerData n) ≤ B * (sourcePsi δ + sourceRho n + δ)) ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | |Y n ω| < |X n ω|})
        atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (X n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  apply adaptiveLocalization M X hm hb
  intro ε hε
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hψ : Tendsto (fun δ => B * (sourcePsi δ + δ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul,add_zero,mul_zero] using
      ((continuousAt_sourcePsi_zero.tendsto.comp ht).add ht).const_mul B
  obtain ⟨δ,hδ,h₂,h₁⟩ := ((hψ.eventually_lt_const hε).and
    ((ht.eventually_lt_const zero_lt_one).and self_mem_nhdsWithin)).exists
  obtain ⟨Y,hY,hprob⟩ := hloc δ h₁ h₂.le
  refine ⟨Y,fun n => (hY n).1,?_,hprob⟩
  have hu : Tendsto (fun n => B * (sourcePsi δ + sourceRho n + δ)) atTop
      (𝓝 (B * (sourcePsi δ + δ))) := by
    simpa only [add_zero] using ((tendsto_sourceRho.const_add (sourcePsi δ)).add_const δ).const_mul B
  filter_upwards [hu.eventually_lt_const hδ] with n hn
  exact (hY n).2.trans hn.le

end ParticleReview
