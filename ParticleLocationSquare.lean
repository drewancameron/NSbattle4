module

public import ParticleLocationCarried
public import ParticleLocationReports
public import ParticleLocationDensity
public import ParticleLocationTwo

/-! # The normalized location walk on a physical square and its restrictions

The drawn displacement is the inverse image of a uniform disc draw
under the fitted matrix. The attempts use a fixed number of independent
blocks and keep the same shape. A truncation changes the allowed set,
rank and reported centres but leaves the proposal normalization alone. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Location
open CurvedRidge Menu
variable {A : Set (ℝ × ℝ)} {m : ℕ} {L : ℝ × ℝ → ℝ}

theorem Family.pull_kernel_map {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {π : Measure E} [IsProbabilityMeasure π] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : Family E π) (f : X → E) (hf : Measurable f) (hp : μ.map f = π)
    (p : Gate.Shape) (x : X) :
    ((F.pull f hf hp).kernel p x).map f = F.kernel p (f x) := by
  ext V hV
  rw [Measure.map_apply hf hV,Family.kernel_apply_set _ p _ (hf hV),
    F.kernel_apply_set p _ hV,F.pull_lintegral_seed f hf hp p x hV]
  by_cases hx : f x ∈ V
  · rw [indicator_of_mem (show x ∈ f ⁻¹' V from hx),indicator_of_mem hx,F.pull_mass_eq]
  · rw [indicator_of_notMem (show x ∉ f ⁻¹' V from hx),indicator_of_notMem hx]

theorem full_eq (p : Gate.Shape) (x : ℝ × ℝ) :
    letI := restricted_probability square_pos
    full.kernel p x = (ellipse MeasurableSet.univ square_pos).kernel p x := by
  let := restricted_probability square_pos
  have hp : prior.map id = restricted univ := by simp [restricted]
  have h := (ellipse MeasurableSet.univ square_pos).pull_kernel_map id measurable_id hp p x
  rw [Measure.map_id] at h
  exact h

theorem full_propose_law (p : Gate.Shape) (x : ℝ × ℝ) :
    (volume[|disc]).map (propose univ p x) = full.kernel p x :=
  (propose_law MeasurableSet.univ square_pos _ (show (ellipse MeasurableSet.univ square_pos).w =
    weight univ from rfl) p x).trans (full_eq p x).symm

/-- One actual simulator across all positive band widths below one half.
The fit can use the two physical axes or any other fixed L² pair. -/
theorem ridge (hm : 0 < m) :
    ∃ S : Simulation (Plateau.witness m hm) Hard.ridgeRank full,
      (∀ (p : Gate.Shape) (j : Fin m) x,
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).draw j x) = (volume[|disc]).map (propose univ p x)) ∧
      S.lift.VectorInference score ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ > 0, S.Fits score δ (bandTime w) := by
  obtain ⟨S,h⟩ := atomlessCLT full measurable_score (fun x => (score_pos x).le) score_bound hm
  refine ⟨S,fun p j x => (S.lift.draw_law p j x).trans (full_propose_law p x).symm,h,?_⟩
  intro w hw hu
  obtain ⟨δ,hδ,he⟩ := native_crossing S.lift hw hu
  exact ⟨δ,hδ,S.fits_at h measurable_score (fun x => (score_pos x).le) score_bound hδ
    (native_time_pos hw hu).le he⟩

/-- Arbitrary positive-mass truncation, including disconnected regions.
The rank is formed again under the restricted prior. -/
theorem truncated_ridge (hA : MeasurableSet A) (ha : 0 < prior.real A) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.scoreRank π score) (ellipse hA ha),
      (∀ (p : Gate.Shape) (j : Fin m) x,
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).draw j x) = (volume[|disc]).map (propose A p x)) ∧
      S.lift.VectorInference score ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, S.Fits score δ t := by
  intro π hπ
  let : NullSingletonClass (π.map score) := Hard.truncated_atomless hA ha
  obtain ⟨S,h⟩ := atomlessCLT (ellipse hA ha) measurable_score (fun x => (score_pos x).le)
    score_bound hm
  exact ⟨S,fun p j x => (S.lift.draw_law p j x).trans
    (propose_law hA ha (ellipse hA ha) rfl p x).symm,h,
    fun {_} => S.fits h measurable_score (fun x => (score_pos x).le) score_bound⟩

/-- The tie coordinate is part of the proposed pair. Every failed
support test or failed strict rank test keeps the old pair. -/
theorem truncated_score (hA : MeasurableSet A) (ha : 0 < prior.real A)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hpos : 0 < (restricted A {x | 0 < L x}).toReal) (hm : 0 < m) :
    let π := restricted A
    let _ : IsProbabilityMeasure π := restricted_probability ha
    let f := fun x : (ℝ × ℝ) × ℝ => L x.1
    ∃ S : Simulation (Plateau.witness m hm) (RandomRank.rank π L) (ellipse hA ha).carried,
      (∀ (p : Gate.Shape) (j : Fin m) x,
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((S.lift.presentation p).draw j x) =
            ((volume[|disc]).prod unitDraw).map (proposePair A p x)) ∧
      S.lift.VectorInference f ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ t > 0, S.Fits f δ t := by
  intro π hπ f
  obtain ⟨S,h⟩ := scoreCLT (ellipse hA ha) hL h0 hb hpos hm
  obtain ⟨B,hB⟩ := hb
  exact ⟨S,fun p j x => (S.lift.draw_law p j x).trans (proposePair_law hA ha p x).symm,h,
    fun {_} => S.fits h (hL.comp measurable_fst) (fun x => h0 x.1) ⟨B,fun x => hB x.1⟩⟩

end ParticleReview.Location
