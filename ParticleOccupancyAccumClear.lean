module

public import ParticleOccupancyAccum
public import ParticleOccupancyStop
public import ParticleOccupancyReciprocal

/-! # From a prefix count to strict clearance at the physical stop

The price of failing to clear is proportional to the prefix probability,
apart from a single exceptional set of arbitrarily small probability.
The comparison holds uniformly over all strict cuts and all prefix events. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The reciprocal estimate after the deterministic comparison and removal
of the exceptional set. One choice of constants covers all tolerances at
or below a fixed multiple of the population mesh. -/
theorem occupancy_clear_bound (D : ℝ) :
    ∃ W : ℝ, 0 < W ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ {ρ : ℝ}, 0 < ρ → population n * ρ ≤ D →
      let R := occupancyScale n ρ
      let j := occupancyStart n R
      ∀ {a m : ℝ} {E : Set (Noise M.toSamplerData n)}, 2 ≤ m →
        MeasurableSet[deletionSigma M.toSamplerData n j] E →
        (∀ ω ∈ E, m ≤ strictCount M a n ω j) →
        (runLaw M.toSamplerData n).real {ω | ω ∈ E ∧ a ≤ currentMass M n ω
          (stopIndex M.toSamplerData n ω ρ)} ≤
            W * exp (-(R/8)) / (m-1) * (runLaw M.toSamplerData n).real E + ε := by
  obtain ⟨C,hC,h⟩ := gaussian_reciprocal_bound M
  obtain ⟨A,_,hA⟩ := occupancy_accumulated M hC
  obtain ⟨b,hb,ht⟩ := occupancy_before_stop M D
  refine ⟨exp (3+b+C*A),exp_pos _,fun ε hε => ?_⟩
  filter_upwards [occupancy_clearance_window b A hC,ht,hA.eventually_le_const hε] with n hw hk he
  intro ρ hρ hD R j a m E hm hE hmE
  have hR : 1 ≤ R := one_le_occupancyScale n ρ
  let k := occupancyEnd n R b
  have hjk : j ≤ k := (hw R hR).1
  have hbound := h (D := A+R/(8*C)) hjk hm hE hmE
  have hf := occupancy_factor n b A hC hR
  dsimp only at hf
  rw [sub_eq_add_neg (3+b+C*A),exp_add (3+b+C*A)] at hf
  have hup := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf
    (show 0 ≤ m-1 by linarith only [hm])) (measureReal_nonneg (μ := runLaw M.toSamplerData n)
      (s := E))
  rw [mul_assoc,div_mul_eq_mul_div,mul_comm ((runLaw M.toSamplerData n).real E)] at hbound
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (hbound.trans hup) he))
  rintro ω ⟨hω,hq⟩
  by_cases hsum : (∑ i ∈ Finset.Ico j k, currentMass M n ω i / population n) ≤ A + R/(8*C)
  · exact Or.inl ⟨hω,hq.trans (antitone_currentMass M n ω (hk hρ hD ω)),hsum⟩
  exact Or.inr ⟨R,b,hR,hb,lt_of_not_ge hsum⟩

/-- Uniform transfer from any prefix event with a count of at least m
to the first uncapped strict hit. -/
theorem occupancy_clear {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (D : ℝ)
    (hD : ∀ᶠ n in atTop, population n * δ n ≤ D) :
    ∃ W : ℝ, 0 < W ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      let j := occupancyStart n (occupancyScale n (δ n))
      ∀ {a m : ℝ} {E : Set (Noise M.toSamplerData n)}, 2 ≤ m →
        MeasurableSet[deletionSigma M.toSamplerData n j] E →
        (∀ ω ∈ E, m ≤ strictCount M a n ω j) →
        (runLaw M.toSamplerData n).real {ω | ω ∈ E ∧ a ≤ currentMass M n ω
          (stopIndex M.toSamplerData n ω (δ n))} ≤
            W / (m-1) * (runLaw M.toSamplerData n).real E + ε := by
  obtain ⟨W,hW,h⟩ := occupancy_clear_bound M D
  refine ⟨W,hW,fun ε hε => ?_⟩
  filter_upwards [hD,h ε hε] with n hn he
  intro j a m E hm hE hmE
  refine (he (hδ n) hn hm hE hmE).trans (add_le_add
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_
      (by linarith only [hm])) measureReal_nonneg) le_rfl)
  exact mul_le_of_le_one_right hW.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (occupancyScale_pos n _).le (by norm_num))))

end ParticleReview.Shrinking
