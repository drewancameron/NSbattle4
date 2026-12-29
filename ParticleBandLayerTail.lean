module

public import ParticleBandMomentDeficit
public import ParticleBandMomentWeight
public import ParticleTimeMomentTail

/-! # Tail estimates for the scaled outside fraction

The comparison with the positive part holds simultaneously at all offsets.
We apply the tail estimate for the strict deficit at deterministic levels only.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- The absolute weight error in units of the exact crossing width. -/
def bandWeightError (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)| / bandWidth n (t n)

theorem bandLayer_error (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (D : ℝ) :
    |bandLayer M δ t n ω D - max 0 (bandAt M δ t n ω D - D)| ≤
      2 * bandWeightError M δ t n ω := by
  let a := r (t n) + D * bandWidth n (t n)
  let k := stopIndex M.toSamplerData n ω (δ n)
  have hid : bandAt M δ t n ω D - D =
      (r (t n) - gridTotal (.gaussian M) (rankMark M a) n ω k) / bandWidth n (t n) := by
    unfold bandAt bandDeficit a k
    rw [div_sub' (bandWidth_pos ..).ne']
    ring_nf
  rw [hid,bandWeightError,← mul_div_assoc]
  exact band_fraction_error M a n ω k (t n)

theorem bandLayer_abs_le (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (D : ℝ) :
    |bandLayer M δ t n ω D| ≤
      |bandAt M δ t n ω D| + |D| + 2 * bandWeightError M δ t n ω := by
  have h := bandLayer_error M δ t n ω D
  let p := max 0 (bandAt M δ t n ω D - D)
  have hp : |p| ≤ |bandAt M δ t n ω D| + |D| := by
    rw [abs_of_nonneg (show 0 ≤ p from le_max_left ..)]
    exact max_le (by positivity) ((le_abs_self _).trans (abs_sub ..))
  rw [add_comm _ (2 * _)]
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ p).trans h)).trans (add_le_add le_rfl hp)

variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hδ hd hbig ht

theorem band_weight_cubic :
    CubicTail (runLaw M.toSamplerData) (bandWeightError M δ t) := by
  obtain ⟨C,hC,h⟩ := band_weight_tail M hδ hd hbig ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro y hy
  exact (measureReal_mono fun _ hw => (le_div_iff₀ (bandWidth_pos n (t n))).mp hw).trans
    (hn y hy)

/-- At each fixed offset a single cubic tail bound holds for all sufficiently large rows. -/
theorem band_layer_tail (D : ℝ) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => |bandLayer M δ t n ω D|) := by
  have hh : CubicTail (runLaw M.toSamplerData) (fun n ω => |bandAt M δ t n ω D|) :=
    band_deficit_tail M hδ hd hbig ht (band_offset_ratio M hδ hd hbig ht D)
  have hc : CubicTail (runLaw M.toSamplerData) (fun _ _ => |D|) :=
    CubicTail.of_bound ((abs_nonneg D).trans_lt (lt_add_one _))
      (Eventually.of_forall fun _ _ => (lt_add_one _).le)
  exact ((hh.add hc).add ((band_weight_cubic M hδ hd hbig ht).const_mul two_pos)).mono
    (Eventually.of_forall fun n ω => bandLayer_abs_le M δ t n ω D)

end ParticleReview.Shrinking
