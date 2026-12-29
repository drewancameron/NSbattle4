module

public import ParticleBandBase
public import ParticleBandLength

/-! # Strict cuts with a prescribed entrance budget above the mesh

At the exact fluid crossing with `N * δ n → ∞`, write `L = log (1 / δ n)`.
The prior mass is uniform on the unit interval, so the strict rank cut
`{y | M.mass y < p}` has prior mass exactly `p` for `0 ≤ p ≤ 1`.

For a fixed budget `τ ≥ 0` the cut at `τ / (N * L)` eventually lies inside
`{z < r (t n)}`, hence inside `{z < 2 * r (t n)}`, and `N * π(A) * L` is
eventually equal to `τ`. The cut at `r (t n)` itself has `N * π(A) * L → ∞`. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- The rank at a positive deterministic time lies strictly between zero and one. -/
theorem band_rank_mem {s : ℝ} (hs : 0 < s) : 0 < r s ∧ r s < 1 := by
  unfold r
  refine ⟨exp_pos _, ?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs)

/-- A strict rank cut inside the cut at `r s`, `s > 0`, has prior mass equal to its level,
is measurable and lies inside the strict cut at `2 * r s`. -/
theorem band_cut_mass {s p : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p ≤ r s) :
    MeasurableSet {y | M.mass y < p} ∧ (∀ y ∈ {y | M.mass y < p}, M.mass y < 2 * r s) ∧
      M.prior.real {y | M.mass y < p} = p := by
  obtain ⟨h0, h1⟩ := band_rank_mem hs
  refine ⟨M.measurable_mass measurableSet_Iio, fun y hy => ?_,
    prior_mass_cut M ⟨hp, hps.trans h1.le⟩⟩
  have hy' : M.mass y < p := hy
  linarith only [hy', hps, h0]

/-- **Prescribed finite entrance budget.** For every `τ ≥ 0` the strict rank cuts at
`τ / (N * log (1 / δ n))` are eventually inside the strict cut at `2 * r (t n)` and have
`N * π(A) * log (1 / δ n) → τ`. -/
theorem band_fill (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ A : ℕ → Set (Point d),
      (∀ᶠ n in atTop, MeasurableSet (A n) ∧ ∀ y ∈ A n, M.mass y < 2 * r (t n)) ∧
      Tendsto (fun n => population n * M.prior.real (A n) * Real.log (1 / δ n))
        atTop (𝓝 τ) := by
  have hlog := occupancy_log hδ hd
  have hNr := band_rank_large M hδ hd hbig ht
  have hev : ∀ᶠ n in atTop, 0 < Real.log (1 / δ n) ∧
      0 ≤ τ / (population n * Real.log (1 / δ n)) ∧
      τ / (population n * Real.log (1 / δ n)) ≤ r (t n) := by
    filter_upwards [hlog.eventually_ge_atTop 1, hNr.eventually_ge_atTop τ] with n h1 h2
    have hN : 0 < population n := by unfold population; positivity
    have hL : 0 < Real.log (1 / δ n) := lt_of_lt_of_le one_pos h1
    have hr : 0 < r (t n) := (band_rank_mem (ht n).1).1
    refine ⟨hL, by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h2, mul_nonneg (mul_nonneg hN.le hr.le) (sub_nonneg.mpr h1)]
  refine ⟨fun n => {y | M.mass y < τ / (population n * Real.log (1 / δ n))}, ?_, ?_⟩
  · filter_upwards [hev] with n hn
    have h := band_cut_mass M (ht n).1 hn.2.1 hn.2.2
    exact ⟨h.1, h.2.1⟩
  · refine (tendsto_const_nhds (x := τ)).congr' ?_
    filter_upwards [hev] with n hn
    have hN : 0 < population n := by unfold population; positivity
    change τ = population n *
      M.prior.real {y | M.mass y < τ / (population n * Real.log (1 / δ n))} *
        Real.log (1 / δ n)
    rw [(band_cut_mass M (ht n).1 hn.2.1 hn.2.2).2.2, mul_right_comm, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (mul_pos hN hn.1).ne']

/-- **Divergent entrance budget.** The strict rank cuts at `r (t n)` are inside the strict
cut at `2 * r (t n)` and have `N * π(A) * log (1 / δ n) → ∞`. -/
theorem band_fill_top (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    ∃ A : ℕ → Set (Point d),
      (∀ᶠ n in atTop, MeasurableSet (A n) ∧ ∀ y ∈ A n, M.mass y < 2 * r (t n)) ∧
      Tendsto (fun n => population n * M.prior.real (A n) * Real.log (1 / δ n))
        atTop atTop := by
  have hcut (n : ℕ) := band_cut_mass M (ht n).1 (band_rank_mem (ht n).1).1.le le_rfl
  refine ⟨fun n => {y | M.mass y < r (t n)},
    Eventually.of_forall fun n => ⟨(hcut n).1, (hcut n).2.1⟩, ?_⟩
  refine ((band_rank_large M hδ hd hbig ht).atTop_mul_atTop₀
    (occupancy_log hδ hd)).congr fun n => ?_
  change population n * r (t n) * Real.log (1 / δ n) =
    population n * M.prior.real {y | M.mass y < r (t n)} * Real.log (1 / δ n)
  rw [(hcut n).2.2]

end ParticleReview.Shrinking
