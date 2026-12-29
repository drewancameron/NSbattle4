module

public import ParticleClockFit
public import ParticleFamilyMoments

/-! # From one founder's moment to every live family through an event

Each birth adds to the record of exactly one initial family, including
accepted moves. The record is monotone even after a family goes extinct. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- A single terminal sum of powers controls the entire prefix, including
every label at initialization and the newborn at the last event. -/
theorem family_tail_of_moment (n k q : ℕ) {B x : ℝ} (hx : 0 < x)
    (hm : ∀ a, (∫ ω, familyRecordCount S n k a ω ^ q ∂runLaw M.toSamplerData n) ≤ B) :
    (runLaw M.toSamplerData n).real {ω | ∃ j ≤ k, ∃ a,
      x ≤ familyRecordCount S n j a ω} ≤ population n * B / x^q := by
  let R (a : Label n) (ω : Noise M.toSamplerData n) := familyRecordCount S n k a ω ^ q
  have hi (a) : Integrable (R a) (runLaw M.toSamplerData n) :=
    integrable_familyRecordCount_pow S n k a q
  have hp (ω a) : 0 ≤ R a ω :=
    pow_nonneg (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1) q
  let Y (ω : Noise M.toSamplerData n) := ∑ a, R a ω
  have hy : Integrable Y (runLaw M.toSamplerData n) :=
    integrable_finsetSum _ (fun a _ => hi a)
  have hy0 (ω) : 0 ≤ Y ω := Finset.sum_nonneg fun a _ => hp ω a
  rw [le_div_iff₀ (pow_pos hx _), mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ hy0) hy (x^q)).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx.le _)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨j,hj,a,ha⟩
    have h := ha.trans (familyRecordCount_mono S n a ω hj)
    exact (pow_le_pow_left₀ hx.le h q).trans (Finset.single_le_sum (f := fun b => R b ω)
      (fun b _ => hp ω b) (Finset.mem_univ a))
  · unfold Y
    rw [integral_finsetSum _ (fun a _ => hi a)]
    exact (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hm a)).trans_eq
      (by simp [Label,population])

end ParticleReview.Shrinking
