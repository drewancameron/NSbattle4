module

public import RefreshDriftBound
public import HigherWordSourceMoments

/-! # The Gaussian sampler meets the schedule source hypothesis

Check G4.18 on the coupled sampler before applying the general depth and
drift reductions. The two source processes agree before taking any supremum. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace NestedSampling.RefreshSchedule
variable {d m : ℕ} (M : Model d)

theorem gaussian_birthInnovation (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (gaussian M).birthInnovation n k f = NestedSampling.birthInnovation M.toSamplerData n k f := by
  funext ω
  simp only [birthInnovation, NestedSampling.birthInnovation, gaussian_birth, gaussian_live,
    gaussian_survivorRefreshMean M _ _ hf hb]

theorem gaussian_interpolatedSource (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (gaussian M).interpolatedSource n f = NestedSampling.interpolatedSource M.toSamplerData n f := by
  funext ω t
  simp only [interpolatedSource, NestedSampling.interpolatedSource, gaussian_liveMean, birthNoiseAt,
    NestedSampling.birthNoiseAt, birthNoiseSum, NestedSampling.birthNoiseSum,
    gaussian_birthInnovation M _ _ hf hb]

theorem gaussian_wordOrbitSource {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (k n : ℕ) (H : ℝ) :
    (gaussian M).wordOrbitSource F k n H = NestedSampling.wordOrbitSource M F k n H := by
  funext ω
  apply iSup_congr
  intro z
  have he : (gaussian M).wordOrbitTest F z = NestedSampling.wordOrbitTest M F z := by
    rw [wordOrbitTest, gaussian_moves]
    exact refreshWordTest_gaussian_eq_wordTest M _ (hF _) (hb _) _
  obtain ⟨hm, hB⟩ := NestedSampling.wordOrbitTest_properties M hF hb z
  rw [he, gaussian_interpolatedSource M n hm hB]

/-- The same uniform-in-leaves moment hypothesis as the general depth reduction. -/
theorem gaussian_wordOrbitSource_uniform_order [NeZero m] (p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n : ℕ,
        MemLp ((gaussian M).wordOrbitSource F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm ((gaussian M).wordOrbitSource F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2 := by
  obtain ⟨B,hB,h⟩ := wordOrbitSource_uniform_order (m := m) M p hp hH
  refine ⟨B,hB,?_⟩
  intro F hF hb k n
  rw [gaussian_wordOrbitSource M hF hb]
  exact h F hF hb k n

theorem gaussian_sourceBound {H : ℝ} (hH : 0 ≤ H) :
    ∃ B, 0 ≤ B ∧ (gaussian M).SourceBound H B := by
  obtain ⟨B,hB,h⟩ := gaussian_wordOrbitSource_uniform_order (m := 2) M 2 (by decide) hH
  refine ⟨B,hB,?_⟩
  intro F hF hb k n
  simpa using h F hF hb k n

/-- G3.44 for the coupled Gaussian rows through the schedule source and bin
argument, independently of the original Gaussian drift moment theorem. -/
theorem gaussian_driftBound_via_source {H : ℝ} (hH : 0 ≤ H) :
    ∃ C, (gaussian M).DriftBound H C := by
  obtain ⟨B,hB,h⟩ := gaussian_sourceBound M hH
  exact (gaussian M).driftBound_of_source (gaussian_reversible M) hH hB h

end NestedSampling.RefreshSchedule
