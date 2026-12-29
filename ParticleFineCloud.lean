module

public import ParticleFineCollapse

/-! # Live ranks concentrate at the same random point

The scaled maximum need not approach a deterministic number. Nevertheless
only a vanishing fraction of the live cloud can be a fixed scaled distance
below it. This statement counts all copies on the stopped row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d}

theorem fine_cloud_bound {L ε : ℝ} (hL : 0 < L) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    ε * (strictCount M (currentMass M n ω k - ε / L) n ω k / population n) ≤
      L * currentMass M n ω k - fineMoment M L 1 n ω k := by
  have hN : 0 < population n := by unfold population; positivity
  rw [← mul_div_assoc,fineMoment,strictCount,le_sub_iff_add_le,← add_div,div_le_iff₀ hN,
    Finset.mul_sum,← Finset.sum_add_distrib]
  have he : L * currentMass M n ω k * population n =
      ∑ _i : Label n, L * currentMass M n ω k := by simp [Label,population,mul_comm]
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  rw [rpow_one,rankMark,cutTest]
  split
  · rename_i h
    rw [mul_one]
    have hi := (div_lt_iff₀' hL).mp (lt_sub_comm.mp h)
    linarith
  · simpa only [mul_zero,zero_add] using
      mul_le_mul_of_nonneg_left (mass_live_le_currentMass M n ω k i) hL.le

theorem submesh_live_concentration (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      let k := stopIndex M.toSamplerData n ω (δ n)
      η ≤ strictCount M (currentMass M n ω k -
        ε / (population n * occupancyScale n (δ n))) n ω k / population n}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (submesh_rank_collapse M hx hδ hr zero_lt_one _ (mul_pos he hη))
    (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ω h
  rw [mem_ofPred_eq,rpow_one]
  exact (mul_le_mul_of_nonneg_left h he.le).trans
    ((fine_cloud_bound M (occupancyNorm_pos n (δ n)) n ω _).trans (le_abs_self _))

end ParticleReview.Shrinking
