module

public import ParticleBandWeight
public import ParticleBandTotal
public import ParticleBandBridge
public import ParticleBandGeometry

/-! # Live layers outside a fixed level of the cutoff band

At the first strict uncapped hit above the population mesh, the fraction
of live labels whose rank is at least `r + D * bandWidth` is tight on the
scale of the reciprocal square root of the expected count `population * r`.
The strict rank mark excludes a label tied at the test rank, so ties are
counted in this outside fraction. The level `D` is any fixed real number. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- Deterministic step. A weight within `w` of `r₀`, with `w ≤ r₀/2`, and a
completed total within `B*w` of the level `r₀ + D*w` bound the outside
fraction `x` in the identity `x * v = max 0 (v - G)`. -/
theorem band_layer_bound {x v G r₀ w B D : ℝ} (hw : 0 < w) (hwr : w ≤ r₀ / 2)
    (hx : x * v = max 0 (v - G)) (hv : |v - r₀| < w)
    (hG : |G - (r₀ + D * w)| < B * w) (hB : 0 < B) :
    r₀ / w * x < 2 * (1 + |D| + B) := by
  rw [abs_lt] at hv hG
  have hD := neg_abs_le D
  have hD0 := abs_nonneg D
  have hv' : r₀ / 2 < v := by linarith
  have hDw : -(|D| * w) ≤ D * w := by nlinarith
  have hmax : x * v < (1 + |D| + B) * w := by
    rw [hx]
    exact max_lt (by positivity) (by linarith)
  have hx0 : 0 ≤ x := by
    by_contra h
    have h1 : x * v < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (by linarith)
    have h2 := le_max_left 0 (v - G)
    linarith
  have h3 := mul_nonneg hx0 (sub_nonneg.mpr hv'.le)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hw]
  nlinarith

/-- At the first strict uncapped hit, the live fraction at rank at least
`r + D * bandWidth` is of order `1 / √(N r)` for every fixed real level `D`.
Labels tied at the test rank are outside the strict cut and are counted. -/
theorem band_layer_tight (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      B ≤ Real.sqrt (population n * r (t n)) *
        (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
          (rankMark M (r (t n) + D * bandWidth n (t n))))} ≤ η := by
  obtain ⟨B,hB,h⟩ := band_total M hδ hd hbig ht (half_pos hη)
  have hv := band_weight_all M hδ hd ht zero_lt_one
  simp only [one_mul] at hv
  have hrel := (band_relative (band_rank_large M hδ hd hbig ht)).const_mul (|D| + 1)
  rw [mul_zero] at hrel
  have hD0 := abs_nonneg D
  refine ⟨2 * (1 + |D| + B),by positivity,?_⟩
  filter_upwards [h,hv.eventually_le_const (half_pos hη),
    hrel.eventually_lt_const (half_pos one_pos)] with n hn hw hs
  have hr : 0 < r (t n) := exp_pos _
  have hw0 := bandWidth_pos n (t n)
  have hlt : (|D| + 1) * bandWidth n (t n) < r (t n) / 2 := by
    rw [← mul_div_assoc,div_lt_iff₀ hr] at hs
    linarith
  have hDw : |D * bandWidth n (t n)| ≤ |D| * bandWidth n (t n) := by
    rw [abs_mul,abs_of_pos hw0]
  rw [abs_le] at hDw
  have ha : r (t n) + D * bandWidth n (t n) ∈ Ioc (0:ℝ) (2 * r (t n)) :=
    ⟨by nlinarith,by nlinarith⟩
  have hroot : Real.sqrt (population n * r (t n)) = r (t n) / bandWidth n (t n) := by
    rw [← inv_inv (Real.sqrt _),← band_relative_eq,inv_div]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hw (hn _ ha)).trans_eq (add_halves η)))
  intro ω hω
  by_contra hb
  have h1 : |remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)| <
      bandWidth n (t n) := lt_of_not_ge fun h => hb (Or.inl h)
  have h2 := lt_of_not_ge fun h => hb (Or.inr ⟨stopIndex M.toSamplerData n ω (δ n),h⟩)
  have key := band_layer_bound hw0 (by nlinarith)
    (band_fraction_identity M (r (t n) + D * bandWidth n (t n)) n ω
      (stopIndex M.toSamplerData n ω (δ n))) h1 h2 hB
  rw [← hroot] at key
  exact hω.not_gt key

end ParticleReview.Shrinking
