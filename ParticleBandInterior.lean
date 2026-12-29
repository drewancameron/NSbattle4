module

public import ParticleBandThin
public import ParticleBandVisit

/-! # A conditional live absence law at an interior offset

If the two cutoff events at the edges of a target have the same
limiting probability, only the lower one needs a fixed-prefix
approximation. The proof uses the original run for all three events. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

/-- Conditional on a limit for the two cutoff tests and a prefix
approximation for the lower event, the live absence law is explicit. -/
theorem band_thin_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ))
    {a b : ℕ → ℝ} {p : ℝ} (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (ha : ∀ᶠ n in atTop, ∀ y ∈ A n, a n ≤ M.mass y)
    (hb : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < b n)
    (hE : FinePrefix M (fun n => {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a n}))
    (hl : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a n}) atTop (𝓝 p))
    (hu : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < b n}) atTop (𝓝 p)) :
    Tendsto (fun n => bandAbsent M δ n (A n)) atTop
      (𝓝 (p + exp (-(fineRate M x * τ)) * (1-p))) := by
  have hz := band_visit M hx hδ hd hbig ht hA hs hτ
  have hj := band_visit_joint M hx hδ hd hbig ht hA hs hτ hE hl
  rw [mul_sub,mul_one,← add_sub_assoc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hl.add hz).sub hj)
    ((hu.add hz).sub hj) ?_ ?_
  · filter_upwards [ha] with n hn
    exact band_thin_lower M δ n (A n) (a n) (hA n) hn
  · filter_upwards [hb,hab] with n hn hab'
    refine (band_thin_upper M δ n (A n) (b n) (hA n) hn).trans ?_
    refine sub_le_sub_left (measureReal_mono ?_) _
    exact fun _ h => ⟨lt_of_lt_of_le h.1 hab',h.2⟩

end ParticleReview.Shrinking
