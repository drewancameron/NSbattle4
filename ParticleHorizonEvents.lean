module

public import ParticleHorizonRestrict

/-! # Two-sided comparison of raw path events with a continuous law

Use outer probabilities and a measurable inner bound. No Borel
measurability into the uniform topology is needed for the raw paths.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling Metric
namespace ParticleReview.Shrinking
variable {Ω : Type*} [MeasurableSpace Ω] {a : ℕ} {B : ℝ}

/-- A uniform neighbourhood of an arbitrary set of vector paths, allowing
discontinuous paths in both arguments. -/
def pathNear (ε : ℝ) (A : Set (ClockInterval B → Fin a → ℝ))
    (w : ClockInterval B → Fin a → ℝ) : Prop :=
  ∃ v ∈ A, ∃ r : ℝ, r < ε ∧ ∀ t, dist (w t) (v t) ≤ r

/-- The lower bound exhibits a measurable subset of the raw event.
Both inequalities use ε for the neighbourhood and the additive allowance. -/
def RawComparison (μ : Measure Ω) (W : Ω → ClockInterval B → Fin a → ℝ)
    (Q : ProbabilityMeasure (LimitPaths B (Fin a))) (ε : ℝ) : Prop :=
  ∀ A : Set (ClockInterval B → Fin a → ℝ),
    μ {ω | W ω ∈ A} ≤ Q.toMeasure {w | pathNear ε A w} + ENNReal.ofReal ε ∧
    ∃ U : Set Ω, MeasurableSet U ∧ U ⊆ {ω | pathNear ε A (W ω)} ∧
      Q.toMeasure {w | (⇑w) ∈ A} ≤ μ U + ENNReal.ofReal ε

private theorem close_interior {ε : ℝ} (he : 0 < ε)
    {A : Set (ClockInterval B → Fin a → ℝ)}
    {w : LimitPaths B (Fin a)} {v : ClockInterval B → Fin a → ℝ}
    (hv : v ∈ A) (hw : ∀ t, dist (w t) (v t) ≤ ε/4) :
    w ∈ interior {z : LimitPaths B (Fin a) | ∃ v ∈ A, ∀ t, dist (z t) (v t) ≤ ε/2} := by
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨ε/4,by positivity,fun z hz => ⟨v,hv,fun t => ?_⟩⟩
  have h := (ContinuousMap.dist_apply_le_dist (f := z) (g := w) t).trans_lt (mem_ball.mp hz)
  exact (dist_triangle _ (w t) _).trans (by linarith [hw t])

theorem rawComparison_of_polygon {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → ClockInterval B → Fin a → ℝ} {X : Ω → LimitPaths B (Fin a)}
    {Q : ProbabilityMeasure (LimitPaths B (Fin a))} {ε : ℝ} (he : 0 < ε)
    (hm : Measurable X) (hl : levyProkhorovDist (μ.map X) Q.toMeasure < ε/4)
    {D : Set Ω} (hd : μ D ≤ ENNReal.ofReal (ε/4))
    (hg : ∀ ω ∉ D, ∀ t, dist (X ω t) (W ω t) ≤ ε/4) :
    RawComparison μ W Q ε := by
  intro A
  let E := interior {z : LimitPaths B (Fin a) | ∃ v ∈ A, ∀ t, dist (z t) (v t) ≤ ε/2}
  have hE : MeasurableSet E := isOpen_interior.measurableSet
  have hL := (ENNReal.lt_ofReal_iff_toReal_lt
    (levyProkhorovEDist_ne_top (μ.map X) Q.toMeasure)).mpr hl
  have h₁ := left_measure_le_of_levyProkhorovEDist_lt hL hE
  have h₂ := right_measure_le_of_levyProkhorovEDist_lt hL hE
  rw [ENNReal.toReal_ofReal (by positivity),Measure.map_apply hm hE] at h₁
  rw [ENNReal.toReal_ofReal (by positivity),Measure.map_apply hm
    isOpen_thickening.measurableSet] at h₂
  have hsum : ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hnear {w : LimitPaths B (Fin a)} (hw : w ∈ thickening (ε/4) E) :
      ∃ v ∈ A, ∃ r : ℝ, r < 3*ε/4 ∧ ∀ t, dist (w t) (v t) ≤ r := by
    obtain ⟨z,hz,hz'⟩ := mem_thickening_iff.mp hw
    obtain ⟨v,hv,h⟩ := interior_subset hz
    refine ⟨v,hv,dist w z + ε/2,by linarith,fun t => ?_⟩
    exact (dist_triangle _ (z t) _).trans
      (add_le_add (ContinuousMap.dist_apply_le_dist t) (h t))
  constructor
  · have hs : {ω | W ω ∈ A} ⊆ (X ⁻¹' E) ∪ D := by
      intro ω hw
      by_cases h : ω ∈ D
      · exact Or.inr h
      exact Or.inl (close_interior he hw (hg ω h))
    apply (measure_mono hs).trans
    apply (measure_union_le _ _).trans
    apply (add_le_add h₁ hd).trans
    rw [add_assoc]
    refine add_le_add (measure_mono ?_) hsum
    intro w hw
    obtain ⟨v,hv,r,hr,h⟩ := hnear hw
    exact ⟨v,hv,r,by linarith,h⟩
  · have hs : {w : LimitPaths B (Fin a) | (⇑w) ∈ A} ⊆ E :=
      fun w hw => close_interior he hw (fun t => by rw [dist_self]; positivity)
    let U := (X ⁻¹' thickening (ε/4) E) \ toMeasurable μ D
    refine ⟨U,(hm isOpen_thickening.measurableSet).diff (measurableSet_toMeasurable ..),?_,?_⟩
    · rintro ω ⟨hw,hd'⟩
      have h : ω ∉ D := fun h => hd' (subset_toMeasurable μ D h)
      obtain ⟨v,hv,r,hr,hh⟩ := hnear (w := X ω) hw
      refine ⟨v,hv,ε/4 + r,by linarith,fun t => ?_⟩
      exact (dist_triangle _ (X ω t) _).trans
        (add_le_add ((dist_comm _ _).trans_le (hg ω h t)) (hh t))
    have ht : X ⁻¹' thickening (ε/4) E ⊆ U ∪ toMeasurable μ D := by
      intro ω hw
      by_cases h : ω ∈ toMeasurable μ D
      · exact Or.inr h
      exact Or.inl ⟨hw,h⟩
    apply ((measure_mono hs).trans h₂).trans
    have hu := (measure_mono (μ := μ) ht).trans (measure_union_le _ _)
    rw [measure_toMeasurable] at hu
    apply (add_le_add (hu.trans (add_le_add le_rfl hd)) le_rfl).trans
    rw [add_assoc]
    exact add_le_add le_rfl hsum

end ParticleReview.Shrinking
