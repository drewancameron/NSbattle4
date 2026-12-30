module

public import ParticleSectionJointCoordinate

/-! # Unscaled reports on a labelled history

The nonnegative score gives the posterior bound on every stream,
including the zero fallback. This controls all exceptional histories
when estimating means and covariances. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X}

namespace SectionCoordinate

def statistic (z L : X → ℝ) (q : SectionCoordinate X) {n : ℕ} (j : ℕ)
    (P : History X n) : ℝ :=
  match q with
  | .total f _ _ => History.total z f n j P
  | .posterior u _ _ => History.posterior z L u n j P

def centre (π : Measure X) (L : X → ℝ) (q : SectionCoordinate X) : ℝ :=
  match q with
  | .total f _ _ => ∫ x, f x ∂π
  | .posterior u _ _ => sectionPosteriorMean π L u

theorem value_eq (π : Measure X) (z L : X → ℝ) (q : SectionCoordinate X)
    {n : ℕ} (j : ℕ) (P : History X n) :
    q.value π z L j P = Real.sqrt (population n) * (q.statistic z L j P - q.centre π L) := by
  cases q <;> rfl

theorem statistic_bound (z : X → ℝ) (h0 : ∀ x, 0 ≤ L x) (q : SectionCoordinate X) :
    ∃ C : ℝ, ∀ n j (P : History X n), |q.statistic z L j P| ≤ C := by
  cases q with
  | total f _ bf =>
    obtain ⟨C,hC⟩ := bf
    exact ⟨C,fun n j P => Slice.total_bound hC z P j⟩
  | posterior u _ bu =>
    obtain ⟨C,hC⟩ := bu
    exact ⟨C,fun n j P => Slice.posterior_bound h0 hC z P j⟩

theorem statistic_through (z L : X → ℝ) (q : SectionCoordinate X)
    {n j : ℕ} {P R : History X n} (h : Slice.Through P R j) :
    q.statistic z L j P = q.statistic z L j R := by
  cases q <;> simp only [statistic,h.total,h.posterior]

theorem statistic_measurable (hz : Measurable z) (hL : Measurable L)
    (q : SectionCoordinate X) {n : ℕ} {J : History X n → ℕ} (hm : Measurable J) :
    Measurable (fun P => q.statistic z L (J P) P) := by
  cases q with
  | total _ hf _ => exact History.measurable_total_index hz hf hm
  | posterior _ hu _ => exact History.measurable_posterior_index hz hL hu hm

theorem statistic_memLp (S : SectionRun π μ ν D Q z F) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (q : SectionCoordinate X)
    {n : ℕ} {J : DirectNoise X Ω n → ℕ} (hm : Measurable J) :
    MemLp (fun ζ => q.statistic z L (J ζ) (directHistory z F n ζ)) 2 (directLaw π μ n) := by
  obtain ⟨C,hC⟩ := q.statistic_bound z h0
  refine .of_bound ?_ C (ae_of_all _ fun ζ => hC n (J ζ) _)
  have hs : Measurable (fun r : DirectNoise X Ω n × ℕ =>
      q.statistic z L r.2 (directHistory z F n r.1)) :=
    measurable_from_prod_countable_left fun j =>
      (q.statistic_measurable S.rank hL (J := fun _ : History X n => j) measurable_const).comp
        (measurable_directHistory S.rank S.draw n)
  exact (hs.comp (measurable_id.prodMk hm)).aestronglyMeasurable

theorem value_memLp (S : SectionRun π μ ν D Q z F) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (q : SectionCoordinate X)
    {n : ℕ} {J : DirectNoise X Ω n → ℕ} (hm : Measurable J) :
    MemLp (fun ζ => q.value π z L (J ζ) (directHistory z F n ζ)) 2 (directLaw π μ n) := by
  simp_rw [value_eq]
  exact ((q.statistic_memLp S hL h0 hm).sub (memLp_const _)).const_mul _

end SectionCoordinate
end ParticleReview.Growing
