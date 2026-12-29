module

public import ParticleOccupancyCutoff
public import ParticleOccupancyNecessary
public import ParticleOccupancyRegimes

/-! # A sharp occupancy test for moving Borel sets at the physical stop

The test uses every fixed scaled strict cut. It allows a different
deterministic Borel set on each row and does not impose a limit on
the ratio of the tolerance to the population mesh width. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {D : ℕ → Set (Point d)}

/-- Along any rows where a fixed scaled cut has substantial missing
mass and bounded entrance opportunity, a miss at the hit has uniformly
positive probability. -/
theorem gaussian_occupancy_miss (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (U : ℝ) (hU : ∀ᶠ n in atTop, population n * δ n ≤ U) :
    ∀ a : ℝ, 0 < a → ∀ η B : ℝ, 0 < η → 0 < B →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
        η ≤ population n * occupancyScale n (δ n) * M.prior.real (occupancyOutside M δ D a n) →
        population n * M.prior.real (occupancyInside M δ D a n) * log (1 / δ n) ≤ B →
        ε ≤ (runLaw M.toSamplerData n).real {ω |
          ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ D n} := by
  obtain ⟨H,c,_,hc,hfill⟩ := occupancy_fill M hδ hd U hU
  intro a ha η B hη hB
  obtain ⟨m,hm,h⟩ := hfill hB.le (show (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  let p := (1:ℝ)/2 * exp (-(H*B)) * occupancyGain c η m
  have hp : 0 < p := mul_pos (by positivity) (occupancyGain_pos hc hη hm)
  refine ⟨p/2,half_pos hp,?_⟩
  filter_upwards [h ha hη (half_pos hp) hD] with n hn hvol hbud
  have he := hn hvol hbud
  change p ≤ _ + p/2 at he
  have hle := sub_le_iff_le_add.mpr he
  rw [sub_half] at hle
  exact hle.trans (measureReal_mono fun _ hω => hω.2)

/-- Necessary and sufficient for a live label in D with probability tending
to one at the first uncapped strict hit, whenever Nδ is eventually bounded. -/
theorem gaussian_occupancy_iff (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (U : ℝ) (hU : ∀ᶠ n in atTop, population n * δ n ≤ U) :
    ModePresent M δ D ↔ OccupancyCondition M δ D :=
  ⟨occupancy_necessary M hD hδ hd (gaussian_occupancy_miss M hD hδ hd U hU),
    occupancy_sufficient M hD hδ hd (occupancy_upper M hδ hd U hU)⟩

/-- If the tolerance is comparable to the population mesh width, test
the entrance opportunity inside every fixed cut a/N. -/
theorem mesh_occupancy_iff (hD : ∀ n, MeasurableSet (D n))
    (hδ : ∀ n, 0 < δ n) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    ModePresent M δ D ↔ ∀ a : ℝ, 0 < a →
      ModeLarge M δ (fun n => D n ∩ {x | M.mass x < a / population n}) :=
  (gaussian_occupancy_iff M hD hδ (mesh_tolerance_zero hr) _
    (hr.eventually_le_const (lt_add_one ρ))).trans
      (occupancy_condition_of_lower M hD hδ (mesh_tolerance_zero hr) (half_pos hρ)
        (hr.eventually_const_le (half_lt_self hρ)))

theorem mesh_occupancy_exact (hD : ∀ n, MeasurableSet (D n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ModePresent M (fun n => ρ / population n) D ↔ ∀ a : ℝ, 0 < a →
      ModeLarge M (fun n => ρ / population n)
        (fun n => D n ∩ {x | M.mass x < a / population n}) :=
  mesh_occupancy_iff M hD (fun n => div_pos hρ (by unfold population; positivity)) hρ
    (tendsto_const_nhds.congr fun n =>
      (mul_div_cancel₀ ρ (show population n ≠ 0 by unfold population; positivity)).symm)

end ParticleReview.Shrinking
