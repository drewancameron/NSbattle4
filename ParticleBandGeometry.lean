module

public import ParticleBandBase

/-! # Scale geometry of the cutoff band

Whenever the expected live count `population n * r (t n)` inside the fluid cut diverges, the
square-root band `bandWidth n (t n)` is negligible relative to the cut `r (t n)`.  Fixed multiples
of the band therefore stay inside `(0, 2 r]`, and a slowly diverging multiple is still negligible.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling Set
namespace ParticleReview.Shrinking
variable {t : ℕ → ℝ}

/-- The relative band width is the reciprocal square root of the expected count. -/
theorem band_relative_eq (n : ℕ) (s : ℝ) :
    bandWidth n s / r s = (Real.sqrt (population n * r s))⁻¹ := by
  have hN : 0 < population n := by unfold population; positivity
  have hr : 0 < r s := exp_pos _
  unfold bandWidth
  rw [show r s / population n = r s ^ 2 / (population n * r s) by field_simp,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le, div_right_comm, div_self hr.ne', one_div]

/-- The band is negligible relative to the fluid cut when the expected count diverges. -/
theorem band_relative (hbig : Tendsto (fun n => population n * r (t n)) atTop atTop) :
    Tendsto (fun n => bandWidth n (t n) / r (t n)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hbig)).congr
    fun n => (band_relative_eq n (t n)).symm

/-- Both cuts `r ± A * bandWidth` eventually lie in `(0, 2 r]`. -/
theorem band_levels (hbig : Tendsto (fun n => population n * r (t n)) atTop atTop)
    (A : ℝ) (ha : 0 < A) :
    ∀ᶠ n in atTop,
      (r (t n) - A * bandWidth n (t n)) ∈ Ioc (0 : ℝ) (2 * r (t n)) ∧
      (r (t n) + A * bandWidth n (t n)) ∈ Ioc (0 : ℝ) (2 * r (t n)) := by
  have h := (band_relative hbig).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const one_pos] with n hn
  have hr : 0 < r (t n) := exp_pos _
  have hpos : 0 < A * bandWidth n (t n) := mul_pos ha (bandWidth_pos n (t n))
  have hlt : A * bandWidth n (t n) < r (t n) := by
    rwa [← mul_div_assoc, div_lt_one hr] at hn
  simp only [mem_Ioc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- A positive diverging multiple of the band that is still negligible relative to the cut. -/
theorem band_slow (hbig : Tendsto (fun n => population n * r (t n)) atTop atTop) :
    ∃ w : ℕ → ℝ, (∀ n, 0 < w n) ∧ Tendsto w atTop atTop ∧
      Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0) := by
  have hpos : ∀ n, 0 < Real.sqrt (population n * r (t n)) := fun n =>
    Real.sqrt_pos.mpr (mul_pos (by unfold population; positivity) (exp_pos _))
  have hroot : Tendsto (fun n => Real.sqrt (Real.sqrt (population n * r (t n)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hbig)
  refine ⟨fun n => Real.sqrt (Real.sqrt (population n * r (t n))),
    fun n => Real.sqrt_pos.mpr (hpos n), hroot, ?_⟩
  refine (tendsto_inv_atTop_zero.comp hroot).congr fun n => ?_
  have hs : 0 < Real.sqrt (Real.sqrt (population n * r (t n))) := Real.sqrt_pos.mpr (hpos n)
  have hx : Real.sqrt (population n * r (t n)) =
      Real.sqrt (Real.sqrt (population n * r (t n))) *
        Real.sqrt (Real.sqrt (population n * r (t n))) :=
    (Real.mul_self_sqrt (hpos n).le).symm
  simp only [Function.comp_apply]
  rw [mul_div_assoc, band_relative_eq]
  generalize Real.sqrt (Real.sqrt (population n * r (t n))) = s at hs hx
  rw [hx, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

end ParticleReview.Shrinking
