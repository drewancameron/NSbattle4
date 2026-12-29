module

public import ParticleAdaptiveRaw
import all ParticleAdaptiveRawPath

/-! # Moment inputs to the raw transfer and the deterministic oracle -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {H κ : ℝ}

/-- II.1 moment inputs at one fixed horizon for every positive integer order.
The condition itself imposes no spectral bounds on the rule. -/
structure AdaptiveRule.FloorMoments (S : AdaptiveRule M) (H : ℝ) : Prop where
  report : ∀ (F : AdaptiveReport d H) (p : ℕ), 0 < p → ∃ D : ℝ, ∀ n,
    MemLp (S.reportValue F n) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.reportValue F n) p (runLaw M.toSamplerData n) ≤ D
  physical : ∀ {a : ℕ} (F : Fin a → PhysicalTest d) (p : ℕ), 0 < p →
    let X := fun n ω => pathSup H (S.physicalValue F n ω)
    let Y := fun n ω => pathSup H (S.physicalPolygon F H n ω)
    ∃ B : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ B ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ B

theorem rawOracle_floorMoments (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H) :
    (rawOracleRule M κ).FloorMoments H := by
  obtain ⟨c,C,h⟩ := rawBand_exists M hκ H
  let A := rawOracleRule M κ
  let S := oracleRule M c C κ
  constructor
  · intro F p hp
    have he : A.reportValue F = S.reportValue F :=
      funext fun n => funext fun ω => (h.oracle_agreement hH ω).reportValue F
    rw [show (rawOracleRule M κ).reportValue F = _ from he]
    exact S.reportValue_moments κ h.pos h.lt.le (.inr rfl) F p hp
  · intro a F p hp
    have hx : (fun n ω => pathSup H (A.physicalValue F n ω)) =
        (fun n ω => pathSup H (S.physicalValue F n ω)) := by
      funext n ω
      unfold pathSup
      exact congrArg iSup (funext fun t => congrArg norm
        ((h.oracle_agreement hH ω).physicalValue F t t.2))
    have hy : (fun n ω => pathSup H (A.physicalPolygon F H n ω)) =
        (fun n ω => pathSup H (S.physicalPolygon F H n ω)) := by
      funext n ω
      unfold pathSup
      apply congrArg iSup
      funext t
      apply congrArg norm
      exact AdaptiveRule.polygon_eq_of_eqOn (by omega : 0 < n+2)
        ((h.oracle_agreement hH ω).physicalValue F) t
    unfold A at hx hy
    rw [hx,hy]
    exact S.physical_pathSup_moment_order κ h.pos h.lt.le (.inr rfl) F hH p hp

end ParticleReview
