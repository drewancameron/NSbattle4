module

public import ParticleBandTransfer
public import ParticleBandJointPrefix
public import ParticleBandLarge

/-! # First visits through the strict hit above the mesh -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

/-- The first visit can occur before a set ceases to be live. This limit
concerns the entire history, including targets beyond the final cutoff. -/
theorem band_visit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ)) :
    Tendsto (fun n => bandAvoid M δ n (A n)) atTop (𝓝 (exp (-(fineRate M x * τ)))) := by
  have hz : Tendsto (fun n => 2*r (t n)) atTop (𝓝 0) := by
    simpa using (band_rank_zero M hδ hd ht).const_mul 2
  have hp := band_pre_miss M hx hδ hd hbig ht hA hs hτ
  simpa only [univ_inter,bandAvoid] using
    band_pre_transfer M hδ hd hA hz hs hτ (fun _ => univ)
      (p := exp (-(fineRate M x * τ))) (by simpa only [univ_inter] using hp)

/-- The miss limit factors against every event approximable by fixed
prefixes whose probability converges. -/
theorem band_visit_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ))
    {E : ∀ n, Set (Noise M.toSamplerData n)} {p : ℝ} (hE : FinePrefix M E)
    (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩ {ω | ω ∈
      occupancyMissed M (A n) n (stopIndex M.toSamplerData n ω (δ n))}))
        atTop (𝓝 (exp (-(fineRate M x * τ)) * p)) := by
  have hz : Tendsto (fun n => 2*r (t n)) atTop (𝓝 0) := by
    simpa using (band_rank_zero M hδ hd ht).const_mul 2
  exact band_pre_transfer M hδ hd hA hz hs hτ E
    (band_pre_joint M hx hδ hd hbig ht hA hs hτ hE hP)

end ParticleReview.Shrinking
