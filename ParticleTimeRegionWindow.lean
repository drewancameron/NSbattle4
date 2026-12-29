module

public import ParticleTimeRegionBlock
public import ParticleTimeRegionScale
public import ParticleTimeRegionSpace
public import ParticleTimeVolumeMesh

/-! # Very late hits require many strict records far from the origin

The criterion keeps only paths with many records in a region where both
the prior density is small and the radius is large. Count them in a
deterministic prefix that ends strictly before the hit on this event.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}

/-- The spatial condition counts actual strict improvements beyond
the best live likelihood. A tied copy contributes nothing. -/
def timeRemoteEvent (a : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | exp (population n) < bestVolume M n ω 0 ∧
    exp (population n)/2 < regionRecords M (timeRegion M n) n ω ⌊exp (a*population n)⌋₊}

theorem measurable_timeRemoteEvent (a : ℝ) (n : ℕ) : MeasurableSet (timeRemoteEvent M a n) :=
  (measurableSet_lt measurable_const ((measurable_bestVolume M n 0).mono
    ((completedFiltration M.toSamplerData n).le 0) le_rfl)).inter
    (measurableSet_lt measurable_const
      ((measurable_regionRecords M (measurableSet_timeRegion M n) n _).mono
        ((completedFiltration M.toSamplerData n).le _) le_rfl))

def timeRemoteWindow (δ t : ℕ → ℝ) (a K : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  timeDelayWindow M δ t a (timeMeshBound (meshTieCost M) K) n ∩ timeRemoteEvent M a n

theorem measurable_timeRemoteWindow (δ t : ℕ → ℝ) (a K : ℝ) (n : ℕ) :
    MeasurableSet (timeRemoteWindow M δ t a K n) :=
  (measurable_timeDelayWindow M δ t a _ n).inter (measurable_timeRemoteEvent M a n)

variable (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))

include hδ hr hρ

/-- A fixed exponential prefix works for every deterministic region of
volume at most half exp(N), uniformly on all sufficiently large rows. -/
theorem firstHitTime_mesh_region :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ S : Set (Point d), MeasurableSet S →
      volume S ≠ ⊤ → volume.real S ≤ exp (population n)/2 →
      (runLaw M.toSamplerData n).real {ω |
        exp (a*population n) < (stopIndex M.toSamplerData n ω (δ n):ℝ) ∧
        regionRecords M S n ω ⌊exp (a*population n)⌋₊ ≤ exp (population n)/2} ≤
          exp (-(exp (population n)) / (2 * population n^2)) :=
  time_region_rows M hδ hr hρ (regionBudget M) (regionRecords M)
    (measurable_regionBudget M) (regionBudget_anti M) (regionBudget_le M)
    (regionBudget_lower M) (regionRecords_mono M) (time_region_block M)

theorem firstHitTime_mesh_remote :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real
      {ω | ω ∉ timeRemoteEvent M a n ∧ exp (a*population n) <
        (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤
      population n * exp (-(exp (population n)) / (2 * population n^2)) := by
  obtain ⟨a,ha,hvol⟩ := firstHitTime_mesh_volume M hδ hr hρ
  obtain ⟨b,_,hreg⟩ := firstHitTime_mesh_region M hδ hr hρ
  refine ⟨max a b,ha.trans_le (le_max_left ..),?_⟩
  filter_upwards [hvol,hreg,timeRegion_bound M] with n hv hr' hs
  have h := hr' (timeRegion M n) (measurableSet_timeRegion M n) (timeRegion_finite M n) hs
  have hN : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hv h).trans (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hN (exp_pos _).le)))
  intro ω hw
  have he (c : ℝ) (hc : c ≤ max a b) : exp (c*population n) ≤ exp (max a b*population n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith))
  by_cases h0 : exp (population n) < bestVolume M n ω 0
  · refine Or.inr ⟨(he b (le_max_right ..)).trans_lt hw.2,le_of_not_gt fun hh => hw.1 ⟨h0,?_⟩⟩
    exact hh.trans_le (regionRecords_mono M _ n ω (Nat.floor_mono (he b (le_max_right ..))))
  exact Or.inl ⟨le_of_not_gt h0,(he a (le_max_left ..)).trans_lt hw.2⟩

variable (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include ht

/-- An exact criterion on every power scale with a weak time limit. -/
theorem mesh_time_remote_criterion {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {Y : A → ℝ} {p : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpeak : p ≤ peakExponent M)
    (hw : TendstoInDistribution (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) atTop Y (runLaw M.toSamplerData) Q) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    (TimeMoments (runLaw M.toSamplerData) (fun n ω => (population n)^p *
      (t n - firstHitTime M (δ n) n ω)) Q Y ↔
    Tendsto (fun n => ∫ ω, ((timeRemoteWindow M δ t a K n).indicator (fun w =>
      (population n)^p * (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0)) := by
  obtain ⟨a,ha,hsmall⟩ := firstHitTime_mesh_remote M hδ hr hρ
  obtain ⟨K,hK,hfar⟩ := firstHitTime_mesh_far M hδ hr hρ
  exact ⟨a,K,ha,hK,mesh_time_restrict_window M hδ hρ ht hp hp' hpeak hw a K hK hfar
    (timeRemoteEvent M a) (measurable_timeRemoteEvent M a) hsmall⟩

end ParticleReview.Shrinking
