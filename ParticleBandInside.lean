module

public import ParticleBandVisit
public import ParticleBandRetain

/-! # Live absence for targets strictly below the cutoff band

The probability that a historical visit fails to persist is bounded by
the lower tail of the physical maximum. This tail vanishes at an inner
level separated from the exact crossing rank by a diverging multiple of
the band width. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

/-- The strict cut protects every earlier visit, including when the
terminal maximum equals the cut level. -/
theorem band_inside_bound (δ : ℕ → ℝ) (n : ℕ) {D : Set (Point d)} {a : ℝ}
    (hs : ∀ y ∈ D, M.mass y < a) :
    bandAbsent M δ n D - bandAvoid M δ n D ∈ Icc 0
      ((runLaw M.toSamplerData n).real {ω |
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a}) := by
  simpa only [univ_inter,bandAbsent,bandAvoid] using band_inner_bound M δ n hs univ

/-- For a finite limiting entrance budget, live absence has the same
limit as avoidance through the entire run up to the first strict hit. -/
theorem band_inside_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop) (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < r (t n) - w n * bandWidth n (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ)) :
    Tendsto (fun n => bandAbsent M δ n (A n)) atTop (𝓝 (exp (-(fineRate M x * τ)))) := by
  have hcut : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n) := by
    filter_upwards [hs,hw.eventually_ge_atTop 0] with n hn hw' y hy
    have hr : 0 < r (t n) := exp_pos _
    exact (hn y hy).trans_le (by
      linarith only [hr,mul_nonneg hw' (bandWidth_pos n (t n)).le])
  have h := band_visit M hx hδ hd hbig ht hA hcut hτ
  simpa only [univ_inter,bandAbsent] using
    band_inner_transfer M hδ hd hbig ht hw hs (fun _ => univ)
      (p := exp (-(fineRate M x * τ))) (by simpa only [univ_inter,bandAvoid] using h)

/-- Live absence in a protected set is asymptotically independent of
events approximable by fixed prefixes. -/
theorem band_inside_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop) (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < r (t n) - w n * bandWidth n (t n))
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ))
    {E : ∀ n, Set (Noise M.toSamplerData n)} {p : ℝ} (hE : FinePrefix M E)
    (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n)) atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩ {ω | ∀ i,
      live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n}))
      atTop (𝓝 (exp (-(fineRate M x * τ)) * p)) := by
  have hcut : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n) := by
    filter_upwards [hs,hw.eventually_ge_atTop 0] with n hn hw' y hy
    have hr : 0 < r (t n) := exp_pos _
    exact (hn y hy).trans_le (by
      linarith only [hr,mul_nonneg hw' (bandWidth_pos n (t n)).le])
  exact band_inner_transfer M hδ hd hbig ht hw hs E
    (band_visit_joint M hx hδ hd hbig ht hA hcut hτ hE hP)

end ParticleReview.Shrinking
