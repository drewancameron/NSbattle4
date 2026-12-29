module

public import ParticleOccupancyCuts
public import ParticleMeshHitLaw

/-! # Cutoff below the population mesh from the occupancy upper tail

When `N δ_N → 0` the extra scale `R_N = 1 + max 0 (log (1 / (N δ_N)))`
diverges.  An upper tail bound for `N R_N q_K` at fixed positive levels then
forces `N q_K → 0` in probability at the first strict evidence stop.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking

variable {d : ℕ}

/-- The occupancy scale diverges when the tolerance is below the population mesh. -/
theorem occupancyScale_tendsto {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    Tendsto (fun n => occupancyScale n (δ n)) atTop atTop := by
  have hpos : ∀ n, 0 < population n * δ n := fun n =>
    mul_pos (by unfold population; positivity) (hδ n)
  have h0 : Tendsto (fun n => population n * δ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun n => 1 / (population n * δ n)) atTop atTop := by
    exact h0.inv_tendsto_nhdsGT_zero.congr fun n => (one_div _).symm
  have hlog : Tendsto (fun n => log (1 / (population n * δ n))) atTop atTop :=
    tendsto_log_atTop.comp hinv
  refine tendsto_atTop_mono (fun n => ?_) hlog
  have h1 : log (1 / (population n * δ n)) ≤ max 0 (log (1 / (population n * δ n))) :=
    le_max_right ..
  unfold occupancyScale
  linarith only [h1]

/-- Below the population mesh, an upper tail bound on the occupancy scale gives
`N q_K → 0` in probability at the first strict evidence stop. -/
theorem submesh_cutoff_of_upper (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (hupper : ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real {ω | a / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ≤ η) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ε ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))})
      atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨a, ha, hev⟩ := hupper (η / 2) (half_pos hη)
  have hR := (occupancyScale_tendsto hδ hρ).eventually_ge_atTop (a / ε)
  obtain ⟨n₀, hn₀⟩ := (hev.and hR).exists_forall_of_atTop
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hprob, hscale⟩ := hn₀ n hn
  have hN : 0 < population n := by unfold population; positivity
  have hs := occupancyNorm_pos n (δ n)
  have hsub : {ω | ε ≤ population n *
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} ⊆
      {ω | a / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} := by
    intro ω hω
    change ε ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) at hω
    change a / (population n * occupancyScale n (δ n)) ≤
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))
    rw [div_le_iff₀ hs]
    have ha' : a ≤ ε * occupancyScale n (δ n) := by
      have := (div_le_iff₀ hε).mp hscale
      linarith only [this, mul_comm (occupancyScale n (δ n)) ε]
    calc a ≤ ε * occupancyScale n (δ n) := ha'
      _ ≤ population n * currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) *
          occupancyScale n (δ n) :=
        mul_le_mul_of_nonneg_right hω (occupancyScale_pos n (δ n)).le
      _ = currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) *
          (population n * occupancyScale n (δ n)) := by ring
  have hle := (measureReal_mono hsub (measure_ne_top _ _)).trans hprob
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hle, hη]

end ParticleReview.Shrinking
