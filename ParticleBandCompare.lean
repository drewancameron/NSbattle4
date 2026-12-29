module

public import ParticleBandEvents
import CutoffDynamics

/-! # Comparing absence at the strict hit with avoidance through the hit

When the terminal maximum is strictly below the outer level, any
present label must belong to the outer cut. When the maximum reaches
the inner level, any earlier visit strictly inside that level persists.
These comparisons hold on the original row without an independence
assumption or a restriction on ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {A : ℕ → Set (Point d)}

/-- Two deterministic rank levels bound live absence by historical
avoidance, up to the corresponding one-sided cutoff probabilities. -/
theorem band_compare (δ : ℕ → ℝ) (n : ℕ) (D : Set (Point d)) (a b : ℝ) :
    let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
    bandAvoid M δ n (D ∩ {y | M.mass y < b}) -
      (runLaw M.toSamplerData n).real {ω | b ≤ currentMass M n ω (K ω)} ≤ bandAbsent M δ n D ∧
    bandAbsent M δ n D ≤ bandAvoid M δ n (D ∩ {y | M.mass y < a}) +
      (runLaw M.toSamplerData n).real {ω | currentMass M n ω (K ω) < a} := by
  intro K
  constructor
  · rw [sub_le_iff_le_add]
    refine (measureReal_mono ?_).trans (measureReal_union_le ..)
    intro ω hw
    exact or_iff_not_imp_right.mpr fun hq i hi =>
      hw _ le_rfl i ⟨hi,(mass_live_le_currentMass M n ω (K ω) i).trans_lt (lt_of_not_ge hq)⟩
  · refine (measureReal_mono ?_).trans (measureReal_union_le ..)
    intro ω hw
    exact or_iff_not_imp_right.mpr fun hq =>
      band_missed_of_live M (A := D ∩ {y | M.mass y < a}) (fun _ hy => hy.2)
        (le_of_not_gt hq) (fun i hi => hw i hi.1)

/-- If every target rank lies at or above the outer level,
live absence at the strict hit tends to certainty. -/
theorem band_outside_limit (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, r (t n) + w n * bandWidth n (t n) ≤ M.mass y) :
    Tendsto (fun n => bandAbsent M δ n (A n)) atTop (𝓝 1) := by
  have hu := (band_high M hδ hd hbig ht hw).const_sub 1
  rw [sub_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_
    (.of_forall fun _ => measureReal_le_one)
  filter_upwards [hs] with n hn
  let b := r (t n) + w n * bandWidth n (t n)
  have he : A n ∩ {y | M.mass y < b} = ∅ :=
    eq_empty_of_forall_notMem fun y h => (hn y h.1).not_gt h.2
  have hc := (band_compare M δ n (A n) b b).1
  rw [he] at hc
  simpa [bandAvoid,occupancyMissed,b] using hc

end ParticleReview.Shrinking
