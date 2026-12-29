module

public import ParticleTimeTravelAssembly
public import ParticleTimeTravelChoices
public import ParticleTimeTravelExceptional
public import ParticleTimeTravelFailure

/-! # Positive mesh travel under the original model assumptions

The exceptional bound pays for an early hit. On ordinary epochs,
the witness event covers every terminal family with one common
error allowance. Both estimates use the original Gaussian row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}
  (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
  (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
include hδ hr hρ

theorem mesh_travel_steps : MeshTravelSteps M δ := by
  obtain ⟨C,hC,hg⟩ := time_travel_good M
  obtain ⟨D,hD,hs⟩ := time_travel_exceptional M hδ hr hρ
  apply meshTravelSteps_of_epoch M hC hD
  filter_upwards [hs,time_travel_ordinary_bounds M] with n hn he
  let α := 1/log (population n)
  let R := timeTravelRadius M.T n
  let B := timeTravelHalf M.T n
  let ε := α/(4*timeTravelPeak M)
  obtain ⟨ha,hR,hd,ht,hf⟩ := he
  exact time_travel_assemble M (hδ n) hR.le hd (timeTravelGood M α R ε n B)
    (measurable_timeTravelGood M α R ε n B) hn hf (hg ha hR ht n B)

/-- Outside probability exp(-N²), the uncapped number of births is
bounded by exp(DN) times one plus the maximum initial radius. -/
theorem mesh_travel_bound : MeshTravelBound M δ :=
  meshTravelBound_of_steps M (mesh_travel_steps M hδ hr hρ)

end ParticleReview.Shrinking
