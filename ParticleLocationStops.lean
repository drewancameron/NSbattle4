module

public import ParticleLocationHistory

/-! # First strict hits for the physical implementation

The deterministic crossing brackets the index for every fixed selector
in the family. Only the subsequent report comparison uses tracking of
a particular reference. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Location
open Menu
/-- Pathwise meaning of the sentinel and the first strict hit, even on
histories of probability zero. This needs no conditions on the proposal. -/
theorem History.first {X : Type*} (rank score : X → ℝ) (δ : ℝ) (n : ℕ) (ξ : History X n) :
    let J := History.index rank score δ n ξ
    let hit := fun k => 1 ≤ k ∧ History.gap rank score δ n k ξ < 0
    (J = 0 ↔ ¬ ∃ k, hit k) ∧ ((∃ k, hit k) → hit J) ∧
      ∀ j, 1 ≤ j → j < J → 0 ≤ History.gap rank score δ n j ξ := by
  classical
  intro J hit
  by_cases h : ∃ k, hit k
  · have he : J = Nat.find h := dite_eq_left h
    rw [he]
    have hs := Nat.find_spec h
    refine ⟨iff_of_false (Nat.ne_of_gt hs.1) (not_not.mpr h),fun _ => hs,?_⟩
    exact fun j hj hlt => le_of_not_gt fun hneg => Nat.find_min h hlt ⟨hj,hneg⟩
  · have he : J = 0 := dite_eq_right h
    exact ⟨iff_of_true he h,fun he' => (h he').elim,
      fun j _ hlt => (Nat.not_lt_zero j (he ▸ hlt)).elim⟩

variable {d : ℕ} {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

def directIndex (M : Model d) (z : E → ℝ) (f : Gate.Shape → E → Ω → E)
    (C : Selector E Gate.Shape) (L : E → ℝ) (δ : ℝ) (n : ℕ) : DirectNoise M E Ω n → ℕ :=
  History.index z L δ n ∘ directHistory M z f C n

structure DirectStop (M : Model d) (π : Measure E) [IsProbabilityMeasure π]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : E → ℝ) (f : Gate.Shape → E → Ω → E)
    (L : E → ℝ) (δ t : ℝ) : Prop where
  positive : 0 < t
  crossing : gapCentre π z L δ t = 0
  before : ∀ s, 0 ≤ s → s < t → 0 < gapCentre π z L δ s
  after : ∀ s, t < s → gapCentre π z L δ s < 0
  measurable : ∀ C n, Measurable (directIndex M z f C L δ n)
  miss : ∀ C, Tendsto (fun n => directLaw M π μ n
    {ζ | directIndex M z f C L δ n ζ = 0}) atTop (𝓝 0)
  consistent : ∀ C, ∀ ε : ℝ, 0 < ε → Tendsto (fun n => directLaw M π μ n
    {ζ | ε ≤ |(directIndex M z f C L δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0)

variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {z L : E → ℝ}
    {F : Family E π} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Gate.Shape → E → Ω → E} {δ t : ℝ} {i : ℝ → Gate.Shape}

theorem DirectStop.unique (h : DirectStop M π μ z f L δ t)
    {s : ℝ} (hs : 0 ≤ s) (he : gapCentre π z L δ s = 0) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact ((h.before s hs hlt).ne' he).elim
  · exact heq
  · exact ((h.after s hgt).ne he).elim

theorem direct_stop {S : Simulation M z F} (h : Implements F μ f) (hL : Measurable L)
    (hs : S.lift.VectorStopped L i δ t) : DirectStop M π μ z f L δ t := by
  have he (C : Selector E Gate.Shape) (n : ℕ) :
      IdentDistrib (S.lift.targetIndex C L δ n) (directIndex M z f C L δ n)
        (targetLaw M π n) (directLaw M π μ n) :=
    (history_law S.lift C h n).comp (History.measurable_index S.hz hL δ n)
  refine ⟨hs.positive,hs.crossing,hs.before,hs.after,
    fun C n => (History.measurable_index S.hz hL δ n).comp
      (measurable_directHistory S.lift C h n),?_,?_⟩
  · intro C
    refine (hs.miss C).congr fun n => ?_
    rw [← show (S.lift.targetIndex C L δ n ⁻¹' {0}) =
        {ζ | ¬ S.lift.targetHit C L δ n ζ} from Set.ext fun _ => S.lift.targetIndex_eq_zero_iff C]
    exact (he C n).measure_mem_eq (measurableSet_singleton 0)
  · intro C ε hε
    refine (hs.consistent C ε hε).congr fun n => ?_
    exact (he C n).measure_mem_eq (s := {k : ℕ | ε ≤ |(k : ℝ) / population n - t|})
      (Set.to_countable _).measurableSet

end ParticleReview.Location
