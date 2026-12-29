module

public import ParticleModerateMode

/-! # Moving sets between inner and outer bounds for the stopped maximum

The levels may depend on the row in any deterministic way. The inner
cut gives a sufficient volume test, the outer cut a necessary test.
Every rank exactly equal to a level lies outside its strict cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ a : ℕ → ℝ} {A : ℕ → Set (Point d)}

/-- The portion of a moving set strictly below the given rank level. -/
def bandSet (A : ℕ → Set (Point d)) (a : ℕ → ℝ) (n : ℕ) :=
  A n ∩ {x | M.mass x < a n}

theorem measurable_bandSet (hA : ∀ n, MeasurableSet (A n)) (a : ℕ → ℝ) (n : ℕ) :
    MeasurableSet (bandSet M A a n) :=
  (hA n).inter (measurableSet_lt M.measurable_mass measurable_const)

/-- Truncation can only increase absence. Its cost is bounded by the
probability that the stopped maximum reaches the level, including ties. -/
theorem band_difference (A : ℕ → Set (Point d)) (δ a : ℕ → ℝ) (n : ℕ) :
    let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
    let miss := fun B : Set (Point d) => (runLaw M.toSamplerData n).real
      {ω | ∀ i, live M.toSamplerData n ω (K ω) i ∉ B}
    miss (bandSet M A a n) - miss (A n) ∈ Icc 0
      ((runLaw M.toSamplerData n).real {ω | a n ≤ currentMass M n ω (K ω)}) := by
  intro K miss
  refine ⟨sub_nonneg.mpr (measureReal_mono fun _ h i hi => h i hi.1),?_⟩
  rw [sub_le_iff_le_add']
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro ω hw
  apply or_iff_not_imp_right.mpr
  intro hq i hi
  exact hw i ⟨hi,(mass_live_le_currentMass M n ω (K ω) i).trans_lt (lt_of_not_ge hq)⟩

/-- With high probability all stopped live labels lie strictly below the
outer level. The event on the left is exactly a maximum event. -/
theorem band_live_outside
    (hup : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      a n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ∃ i,
      a n ≤ M.mass (live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i)})
      atTop (𝓝 0) := by
  simpa only [currentMass,Finset.le_sup'_iff,Finset.mem_univ,true_and] using hup

theorem band_outer_iff (A : ℕ → Set (Point d))
    (hup : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      a n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0)) :
    ModePresent M δ (bandSet M A a) ↔ ModePresent M δ A := by
  refine ⟨fun h => h.mono (.of_forall fun _ => inter_subset_left),fun h => ?_⟩
  unfold ModePresent at h ⊢
  have hh := h.add hup
  rw [zero_add] at hh
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => sub_le_iff_le_add'.mp (band_difference M A δ a n).2) hh

/-- Sufficient volume in the inner cut, with no sign or rate hypothesis
on the levels. In fact the labels in the inner portion suffice. -/
theorem band_inside_cut (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hlo : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a n}) atTop (𝓝 0))
    (h : ModeLarge M δ (bandSet M A a)) : ModePresent M δ (bandSet M A a) :=
  gaussian_mode_sufficient M (measurable_bandSet M hA a)
    (.of_forall fun _ _ hx => hx.2) hδ hd h hlo

/-- For the inner portion itself the volume criterion is exact. -/
theorem band_inner_iff (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    (hlo : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a n}) atTop (𝓝 0)) :
    ModePresent M δ (bandSet M A a) ↔ ModeLarge M δ (bandSet M A a) := by
  refine ⟨fun h => h.large (measurable_bandSet M hA a) ?_ hδ hd,
    band_inside_cut M hA hδ hd hlo⟩
  filter_upwards [ha.eventually_lt_const (show 0 < r 1 from exp_pos _)] with n hn x hx
  exact lt_trans hx.2 hn

theorem band_inside (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    (hlo : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < a n}) atTop (𝓝 0))
    (h : ModeLarge M δ (bandSet M A a)) : ModePresent M δ A :=
  ((band_inner_iff M hA hδ hd ha hlo).mpr h).mono (.of_forall fun _ => inter_subset_left)

theorem band_outside (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0))
    (hup : Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      a n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0))
    (h : ModePresent M δ A) : ModeLarge M δ (bandSet M A a) := by
  refine ((band_outer_iff M A hup).mpr h).large (measurable_bandSet M hA a) ?_ hδ hd
  filter_upwards [ha.eventually_lt_const (show 0 < r 1 from exp_pos _)] with n hn x hx
  exact lt_trans hx.2 hn

end ParticleReview.Shrinking
