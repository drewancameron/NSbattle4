module

public import ParticleAdaptiveBand
public import ParticleAdaptiveCutoff

/-! # Target A step 2 on the two Gaussian rows

Each deterministic leaf family is fixed before taking the suprema over
time and all mixed words. The constants work for every row and depth.
The record estimate uses the constant one among the leaves. No hypothesis
on empirical fit consistency enters any of these conclusions. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {P : Type}

structure AdaptiveBounds (S : AdaptiveRule M) (W : WalkFamily M P) (H : ℝ) : Prop where
  source : ∀ (m : ℕ) [NeZero m] (p : ℕ), 0 < p →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
        MemLp (S.wordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.wordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2
  record : ∀ (m : ℕ) [NeZero m] (p : ℕ), 0 < p →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) → ∀ k n,
        let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord W F k n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2
  cutoff : ∀ p : ℕ, 0 < p →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ B ∧
      MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ≤ B
  atom : ∀ p : ℕ, 0 < p →
    Tendsto (fun n => lpNorm (fun ω => Real.sqrt (population n) *
      S.historicalAtomMaximum n ⌈population n*H⌉₊ ω) p (runLaw M.toSamplerData n)) atTop (𝓝 0)

theorem adaptiveBounds (S : AdaptiveRule M) (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H) : AdaptiveBounds S W H where
  source _ _ p hp := S.wordOrbitSource_uniform_order W E p hp hH
  record _ _ p hp := S.wordOrbitRecord_uniform_order W E hsel p hp hH
  cutoff p hp := S.scaledCurrentCutoff_moments_order W E hsel p hp hH
  atom p hp := S.tendsto_lpNorm_scaled_historicalAtomMaximum_bins E p hp hH

variable (M) {c C H : ℝ}

/-- G4.18–21 and G4.23 for the actual survivor-fitted sampler. -/
theorem clippedBounds (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    AdaptiveBounds (clippedRule M c C κ) (clippedFamily M hc hcC hH) H :=
  adaptiveBounds _ _ (clippedEnvelope M hc hcC κ hH) (clippedSelects M hc hcC κ hH) hH

/-- The same estimates on the oracle's own cloud. -/
theorem oracleBounds (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    AdaptiveBounds (oracleRule M c C κ) (clippedFamily M hc hcC hH) H :=
  adaptiveBounds _ _ (oracleEnvelope M hc hcC κ hH) (oracleSelects M hc hcC κ hH) hH

end ParticleReview
