module

public import ParticleBandHighTail

/-! # Cubic tail estimates for errors at a strict stop

Bounds apply to the positive tail of any nonnegative error estimate.
In particular, the normalized remainder has a cubic tail on the root
population scale for every positive tolerance sequence.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
namespace ParticleReview.Shrinking
section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))

/-- One constant for all sufficiently large rows and all thresholds above one. -/
def CubicTail (X : ∀ n, Ω n → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
    (P n).real {ω | y ≤ X n ω} ≤ C / y ^ 3

variable {P} [∀ n, IsProbabilityMeasure (P n)] {X Y : ∀ n, Ω n → ℝ}

theorem CubicTail.mono (h : CubicTail P X) (hle : ∀ᶠ n in atTop, ∀ ω, Y n ω ≤ X n ω) :
    CubicTail P Y := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hle] with n hn hl
  exact fun y hy => (measureReal_mono (fun ω hw => le_trans hw (hl ω))).trans (hn y hy)


private theorem cubic_of_large {A C : ℝ} (hA : 0 < A) (_hC : 0 < C)
    (h : ∀ᶠ n in atTop, ∀ y : ℝ, A ≤ y → (P n).real {ω | y ≤ X n ω} ≤ C / y ^ 3) :
    CubicTail P X := by
  refine ⟨max (A^3) C,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro y hy
  have hp := zero_lt_one.trans_le hy
  rcases le_total A y with h | h
  · exact (hn y h).trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))
  exact measureReal_le_one.trans ((one_le_div (by positivity)).mpr
    ((pow_le_pow_left₀ hp.le h 3).trans (le_max_left ..)))

theorem CubicTail.of_bound {C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n in atTop, ∀ ω, X n ω ≤ C) : CubicTail P X := by
  apply cubic_of_large (lt_add_one C |>.trans' hC) one_pos
  filter_upwards [h] with n hn
  intro y hy
  have he : {ω | y ≤ X n ω} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω =>
    (lt_add_one C).not_ge (hy.trans (le_trans hω (hn ω)))
  rw [he,measureReal_empty]
  have := (hC.trans (lt_add_one C)).trans_le hy
  positivity

theorem CubicTail.const_mul (h : CubicTail P X) {a : ℝ} (ha : 0 < a) :
    CubicTail P (fun n ω => a * X n ω) := by
  obtain ⟨C,hC,h⟩ := h
  apply cubic_of_large ha (show 0 < C * a^3 by positivity)
  filter_upwards [h] with n hn
  intro y hy
  have hh := hn (y/a) ((one_le_div ha).mpr hy)
  rw [div_pow,div_div_eq_mul_div] at hh
  exact (measureReal_mono fun _ hw => (div_le_iff₀' ha).mpr hw).trans hh

theorem CubicTail.add (h : CubicTail P X) (g : CubicTail P Y) :
    CubicTail P (fun n ω => X n ω + Y n ω) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,g⟩ := g
  apply cubic_of_large two_pos (show 0 < (C+D)*2^3 by positivity)
  filter_upwards [h,g] with n hn gn
  intro y hy
  have hp : 1 ≤ y / 2 := by linarith
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add (hn _ hp) (gn _ hp)).trans_eq ?_))
  · intro ω hw
    change y ≤ X n ω + Y n ω at hw
    exact or_iff_not_imp_left.mpr fun h' => show y/2 ≤ Y n ω by
      linarith only [hw,lt_of_not_ge (show ¬ y/2 ≤ X n ω from h')]
  rw [← add_div,div_pow,div_div_eq_mul_div]

end

variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- This estimate requires no integrability assumption on log likelihood. -/
theorem time_remainder_tail (hδ : ∀ n, 0 < δ n) :
    CubicTail (runLaw M.toSamplerData) (fun n ω => sqrt (population n) *
      |normalizedRemainder M δ n ω - M.evidence|) := by
  obtain ⟨C,hC,h⟩ := gaussian_band_mark_tail M
  let T := fun n ω => total M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
  have hN (n) : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : CubicTail (runLaw M.toSamplerData) (fun n ω => sqrt (population n) *
      |T n ω - M.evidence|) := by
    refine ⟨C,hC,Eventually.of_forall fun n y hy => ?_⟩
    have hp := zero_lt_one.trans_le hy
    have hn := h n 1 y ((div_le_one (zero_lt_one.trans_le (hN n))).mpr (hN n))
      le_rfl hp (EvidenceBounds.likelihood M).meas
      (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
      (fun x hx => ((M.mass_lt_one x).not_ge hx).elim)
    rw [sqrt_one,mul_one] at hn
    refine (measureReal_mono ?_).trans (hn.trans
      (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hy (by decide))))
    intro ω hw
    refine ⟨stopIndex M.toSamplerData n ω (δ n),?_⟩
    have he (k) : gridTotal (.gaussian M) M.likelihood n ω k = total M.toSamplerData n ω k :=
      RefreshSchedule.gaussian_total M n ω k
    rw [he]
    exact hw
  have hu : CubicTail (runLaw M.toSamplerData) (fun _ _ => (1:ℝ)) :=
    CubicTail.of_bound one_pos (Eventually.of_forall fun _ _ => le_rfl)
  refine (hu.add ht).mono (Eventually.of_forall fun n ω => ?_)
  have hp := zero_lt_one.trans_le (hN n)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (T n ω) _) (sqrt_nonneg _)).trans ?_
  rw [mul_add]
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left (normalizedRemainder_gap M hδ n ω) (sqrt_nonneg _)).trans
  rw [← mul_div_assoc,mul_one,div_le_one hp]
  exact sqrt_le_iff.mpr ⟨hp.le,by nlinarith [hN n]⟩

end ParticleReview.Shrinking
