module

public import ParticleBandEvents

/-! # Transfer of joint limits from historical misses to live absence

For targets strictly inside the inner level of the cutoff band, the event
of a historical miss through the physical hit and the event of live
absence at the hit differ only on the lower tail of the physical maximum.
Intersecting both with an arbitrary sequence of events preserves the
limit of the joint probability. No measurability is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {A : ℕ → Set (Point d)}

/-- On any event, live absence at the hit exceeds the historical miss by
at most the probability that the terminal maximum is strictly below a
level strictly dominating the target. -/
theorem band_inner_bound (δ : ℕ → ℝ) (n : ℕ) {D : Set (Point d)} {a : ℝ}
    (hs : ∀ y ∈ D, M.mass y < a) (E : Set (Noise M.toSamplerData n)) :
    (runLaw M.toSamplerData n).real (E ∩ {ω | ∀ i, live M.toSamplerData n ω
        (stopIndex M.toSamplerData n ω (δ n)) i ∉ D}) -
      (runLaw M.toSamplerData n).real (E ∩ {ω | ω ∈ occupancyMissed M D n
        (stopIndex M.toSamplerData n ω (δ n))}) ∈ Icc 0
      ((runLaw M.toSamplerData n).real {ω |
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a}) := by
  refine ⟨sub_nonneg.mpr (measureReal_mono fun ω h => ⟨h.1, h.2 _ le_rfl⟩),
    sub_le_iff_le_add'.mpr ?_⟩
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro ω hm
  exact or_iff_not_imp_right.mpr fun hq =>
    ⟨hm.1, band_missed_of_live M hs (le_of_not_gt hq) hm.2⟩

/-- A joint limit with the historical miss through the physical hit is
also the joint limit with live absence at the hit, for targets eventually
strictly below the inner level of a diverging band. -/
theorem band_inner_transfer (M : Model d) {δ t w : ℕ → ℝ} {A : ℕ → Set (Point d)}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < r (t n) - w n * bandWidth n (t n))
    (E : ∀ n, Set (Noise M.toSamplerData n)) {p : ℝ}
    (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩ {ω | ω ∈
      occupancyMissed M (A n) n (stopIndex M.toSamplerData n ω (δ n))})) atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real (E n ∩ {ω | ∀ i,
      live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n}))
      atTop (𝓝 p) := by
  have hu := hP.add (band_low M hδ hd hbig ht hw)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP hu
    (.of_forall fun n => measureReal_mono fun ω h => ⟨h.1, h.2 _ le_rfl⟩) ?_
  filter_upwards [hs] with n hn
  exact sub_le_iff_le_add'.mp (band_inner_bound M δ n hn (E n)).2

end ParticleReview.Shrinking
