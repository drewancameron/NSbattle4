module

public import ParticleBandAvoid
public import ParticleBandCompare

/-! # Two uniform bounds on live absence above the mesh

The physical hit need not be independent of the visits. Truncate the
target at two deterministic levels, compare with historical avoidance
pathwise, and charge the two one-sided errors separately. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

/-- The inner and outer truncations of every deterministic Borel set
give exponential bounds, with one absolute error for the whole class. -/
theorem gaussian_band_miss (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ D : Set (Point d), MeasurableSet D →
      exp (-(fineRate M x * bandBudget M δ n (D ∩ {y | M.mass y <
        r (t n) + w n * bandWidth n (t n)}))) - ε ≤ bandAbsent M δ n D ∧
      bandAbsent M δ n D ≤ exp (-(fineRate M x * bandBudget M δ n (D ∩ {y | M.mass y <
        r (t n) - w n * bandWidth n (t n)}))) + ε := by
  have h := half_pos he
  filter_upwards [band_sides_of_relative hw hw',gaussian_band_avoid M hx hδ hd hbig ht h,
    (band_low M hδ hd hbig ht hw).eventually_lt_const h,
    (band_high M hδ hd hbig ht hw).eventually_lt_const h] with n hn hv hlo hhi D hD
  let a := r (t n) - w n * bandWidth n (t n)
  let b := r (t n) + w n * bandWidth n (t n)
  have hm (u : ℝ) : MeasurableSet (D ∩ {y | M.mass y < u}) :=
    hD.inter (measurableSet_lt M.measurable_mass measurable_const)
  have hl := (abs_lt.mp (hv _ (hm a) (fun _ hy => lt_of_lt_of_le hy.2 hn.1.2))).2
  have hu := (abs_lt.mp (hv _ (hm b) (fun _ hy => lt_of_lt_of_le hy.2 hn.2.2))).1
  obtain ⟨hl',hu'⟩ := band_compare M δ n D a b
  constructor
  · apply le_trans _ hl'
    unfold b at *
    linarith only [hu,hhi]
  · apply le_trans hu'
    unfold a at *
    linarith only [hl,hlo]

end ParticleReview.Shrinking
