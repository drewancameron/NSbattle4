module

public import ParticleBandEvents
public import ParticleBandPrefix
import StoppingMeasurability

/-! # Transfer of joint limits from the early prefix to the strict hit

Historical avoidance through the physical stop is contained in
avoidance through the deterministic prefix `bandPre`, and at finite
entrance budget the two probabilities differ by an arbitrarily small
amount. Their set difference is therefore negligible. Intersecting
with any events, measurable or not, preserves limits of probabilities.
Probabilities of nonmeasurable intersections are outer measures. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Historical avoidance through the first strict hit is an event. -/
theorem measurableSet_occupancyMissed_stop (M : Model d) {A : Set (Point d)}
    (hA : MeasurableSet A) (n : ℕ) (ρ : ℝ) :
    MeasurableSet {ω | ω ∈ occupancyMissed M A n (stopIndex M.toSamplerData n ω ρ)} := by
  have he : {ω | ω ∈ occupancyMissed M A n (stopIndex M.toSamplerData n ω ρ)} =
      ⋃ k : ℕ, ((fun ω => stopIndex M.toSamplerData n ω ρ) ⁻¹' {k}) ∩
        occupancyMissed M A n k := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨_,rfl,h⟩, fun ⟨k,hk,h⟩ => hk ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    ((measurable_stopIndex M.toSamplerData n ρ) (measurableSet_singleton k)).inter
      (measurableSet_occupancyMissed M hA n k)

/-- Finite-row comparison. When the prefix precedes the stop on every
stream, intersections with an arbitrary set differ by at most the loss
in historical avoidance. -/
theorem band_pre_transfer_bound (M : Model d) {A : Set (Point d)} (hA : MeasurableSet A)
    {n j : ℕ} {ρ η : ℝ} (hj : ∀ ω, j ≤ stopIndex M.toSamplerData n ω ρ)
    (hl : (runLaw M.toSamplerData n).real (occupancyMissed M A n j) ≤
      (runLaw M.toSamplerData n).real {ω | ω ∈ occupancyMissed M A n
        (stopIndex M.toSamplerData n ω ρ)} + η)
    (E : Set (Noise M.toSamplerData n)) :
    |(runLaw M.toSamplerData n).real (E ∩ occupancyMissed M A n j) -
      (runLaw M.toSamplerData n).real (E ∩ {ω | ω ∈ occupancyMissed M A n
        (stopIndex M.toSamplerData n ω ρ)})| ≤ η := by
  set μ := runLaw M.toSamplerData n
  set P := occupancyMissed M A n j
  set S := {ω | ω ∈ occupancyMissed M A n (stopIndex M.toSamplerData n ω ρ)}
  have hS : MeasurableSet S := measurableSet_occupancyMissed_stop M hA n ρ
  have hSP : S ⊆ P := fun ω h k hk => h k (hk.trans (hj ω))
  have hsplit : μ.real (P ∩ S) + μ.real (P \ S) = μ.real P := measureReal_inter_add_sdiff hS
  have hS' : μ.real S ≤ μ.real (P ∩ S) := measureReal_mono fun ω h => ⟨hSP h,h⟩
  have hup : μ.real (E ∩ P) ≤ μ.real (E ∩ S) + μ.real (P \ S) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le ..)
    intro ω hω
    by_cases h : ω ∈ S
    · exact Or.inl ⟨hω.1,h⟩
    · exact Or.inr ⟨hω.2,h⟩
  have hlow : μ.real (E ∩ S) ≤ μ.real (E ∩ P) :=
    measureReal_mono (inter_subset_inter_right E hSP)
  rw [abs_le]
  constructor <;> linarith only [hsplit,hS',hup,hlow,hl]

/-- Limits of joint probabilities with prefix avoidance transfer to
historical avoidance through the strict hit. The companion events need
not be measurable. -/
theorem band_pre_transfer (M : Model d) {δ : ℕ → ℝ} {A : ℕ → Set (Point d)}
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (hA : ∀ n, MeasurableSet (A n))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < a n) {τ : ℝ}
    (hτ : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ))
    (E : ∀ n, Set (Noise M.toSamplerData n)) {p : ℝ}
    (hP : Tendsto (fun n => (runLaw M.toSamplerData n).real
      (E n ∩ occupancyMissed M (A n) n (bandPre n (δ n)))) atTop (𝓝 p)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      (E n ∩ {ω | ω ∈ occupancyMissed M (A n) n
        (stopIndex M.toSamplerData n ω (δ n))})) atTop (𝓝 p) := by
  unfold bandBudget at hτ
  refine hP.congr_dist (tendsto_order.mpr
    ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le dist_nonneg, fun b hb => ?_⟩)
  filter_upwards [band_pre_le_stop M hδ hd,
    band_arrival_lower M hA hδ hd ha hs hτ (half_pos hb)] with n hj hl
  rw [Real.dist_eq]
  exact (band_pre_transfer_bound M (hA n) hj hl (E n)).trans_lt (half_lt_self hb)

end ParticleReview.Shrinking
