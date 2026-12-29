module

public import ParticleBandShift
public import ParticleBandCutoff
public import ParticleBandPolynomial

/-! # Displacement of the physical maximum from approximate centres

When the deterministic displacement dominates the cutoff band, the
maximum at the strict stopping time lies above every fixed multiple
of the band added to the approximate centre, with probability tending
to one. Polynomial tolerances give explicit examples. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t : ℕ → ℝ}

/-- Transfer any diverging downward displacement of a deterministic centre
to the physical maximum, using the same random strict stopping index. -/
theorem band_physical_shift_of_large (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {a : ℕ → ℝ} (hs : Tendsto (fun n => (r (t n) - a n) / bandWidth n (t n)) atTop atTop)
    (B : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - a n ≤
        B * bandWidth n (t n)}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_cutoff_band_growing M hδ hd hbig ht (tendsto_atTop_add_const_right atTop (-B) hs))
  intro ω hω
  change currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - a n ≤
    B * bandWidth n (t n) at hω
  refine le_trans ?_ (neg_le_abs
    (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)))
  rw [add_mul,div_mul_cancel₀ _ (bandWidth_pos n (t n)).ne']
  linarith only [hω]

/-- The physical maximum escapes above the band centred at the exact
remaining integral for every peak exponent. -/
theorem band_physical_shift_corrected_large (hx : M.V x = 0)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hsep : Tendsto (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop atTop)
    (B : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) -
        M.evidence * δ n / (1+δ n) ≤ B * bandWidth n (t n)}) atTop (𝓝 0) :=
  band_physical_shift_of_large M hδ hd hbig ht
    (band_shift_corrected_large M hx hδ hd ht hsep) B

/-- Below exponent one the physical maximum escapes above the band centred at Zδ. -/
theorem band_physical_shift_large (hx : M.V x = 0)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hp : peakExponent M < 1)
    (hsep : Tendsto (fun n => population n * (δ n)^(1+2*peakExponent M)) atTop atTop)
    (B : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) -
        M.evidence * δ n ≤ B * bandWidth n (t n)}) atTop (𝓝 0) :=
  band_physical_shift_of_large M hδ hd hbig ht (band_shift_large M hx hδ hd ht hp hsep) B

/-- For every admissible polynomial power, a single exact deterministic
crossing works for every fixed real multiple of the width. -/
theorem band_physical_shift_polynomial (hx : M.V x = 0) (hp : peakExponent M < 1)
    {α : ℝ} (hα : 0 < α) (hb : α * (1 + 2 * peakExponent M) < 1) :
    let δ := fun n => 1 / (population n)^α
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
      ∀ B : ℝ, Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) -
          M.evidence * δ n ≤ B * bandWidth n (t n)}) atTop (𝓝 0) := by
  obtain ⟨hδ,hd,hbig,hsep⟩ := band_polynomial M hα hb
  obtain ⟨t,ht,_⟩ := gaussian_stopping M hδ hd
  exact ⟨t,ht,band_physical_shift_large M hx hδ hd hbig ht hp hsep⟩

/-- Every model with peak exponent below one admits polynomial tolerances
for which centring the band at Zδ fails. -/
theorem band_physical_shift_example (hx : M.V x = 0) (hp : peakExponent M < 1) :
    ∃ α : ℝ, 0 < α ∧ α * (1 + 2 * peakExponent M) < 1 ∧
      let δ := fun n => 1 / (population n)^α
      ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
        ∀ B : ℝ, Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
          currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) -
            M.evidence * δ n ≤ B * bandWidth n (t n)}) atTop (𝓝 0) := by
  obtain ⟨α,hα,hb⟩ := band_polynomial_exists M
  exact ⟨α,hα,hb,band_physical_shift_polynomial M hx hp hα hb⟩

end ParticleReview.Shrinking
