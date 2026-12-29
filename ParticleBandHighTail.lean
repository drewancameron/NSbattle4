module

public import ParticleBandHighLocal
public import ParticleLateStopControl

/-! # A sixth-power tail for small-cut totals over the full run

At deviation y ≥ 1 choose the intermediate mass √y √a. At that
mass each of the exceptional costs and the localized Markov bound
has order at most y⁻⁶. If the intermediate mass is too large for
localization, use the unrestricted twelfth moment instead. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem sixth {x C y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (h : x * sqrt y ≤ C) :
    x ^ 12 ≤ C ^ 12 / y ^ 6 := by
  rw [le_div_iff₀ (by positivity)]
  have he : sqrt y ^ 12 = y ^ 6 := by
    rw [show 12 = 2*6 by decide, pow_mul,sq_sqrt hy.le]
  rw [← he,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

private theorem local_cost {A B D N a y : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hN : 0 < N) (ha : 1/N ≤ a) (hy : 1 ≤ y) :
    let η := sqrt y * sqrt a
    (D * (a + 1/N) / η^2)^12 + 2 * (A / sqrt N / η)^12 + (B * η / (y * sqrt a))^12 ≤
      ((2*D)^12 + 2 * A^12 + B^12) / y^6 := by
  intro η
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hy' := zero_lt_one.trans_le hy
  have hη : 0 < η := by unfold η; positivity
  have he : η^2 = y*a := by unfold η; rw [mul_pow,sq_sqrt hy'.le,sq_sqrt ha'.le]
  rw [add_div,add_div,mul_div_assoc 2]
  refine add_le_add (add_le_add (sixth (by positivity) hy' ?_)
    (mul_le_mul_of_nonneg_left (sixth (by positivity) hy' ?_) zero_le_two))
    (sixth (by positivity) hy' ?_)
  · rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hy₁ : sqrt y ≤ y := sqrt_le_iff.mpr ⟨hy'.le,by nlinarith⟩
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) hD)
      hy₁ (sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  · have hm : 1 ≤ sqrt N * sqrt a := by
      rw [← sqrt_mul hN.le,one_le_sqrt]
      exact (div_le_iff₀' hN).mp ha
    rw [div_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ A * sqrt y) hm).trans_eq
      (by unfold η; ring)
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold η
    calc
      _ = B * (sqrt y ^ 2 * sqrt a) := by ring
      _ ≤ B * (y * sqrt a) := by rw [sq_sqrt hy'.le]

/-- Simultaneous over all completed events, with a constant uniform in
the row, the support mass above the population mesh, and the deterministic
unit mark. In particular no stopping-index truncation is needed. -/
theorem gaussian_band_mark_tail (M : Model d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a y : ℝ), 1 / population n ≤ a → a ≤ 1 →
      0 < y → SmallCutBound M n a (y * sqrt a) (C / y ^ 6) := by
  obtain ⟨b,B,A,D,hb,hB,hA,hD,h⟩ := High.local_bound M
  obtain ⟨F,hF,hfull⟩ := High.full_bound (High.gaussian_small_noise M)
  let C := 1 + ((2*D)^12 + 2 * A^12 + B^12) + (F/b)^12
  refine ⟨C,by unfold C; positivity,?_⟩
  intro n a y ha _ hy f hf bf hs
  have hN : 0 < population n := by unfold population; positivity
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hd : 0 < y * sqrt a := by positivity
  rcases le_or_gt 1 y with hy₁ | hy₁
  · let η := sqrt y * sqrt a
    have hη : 0 < η := by unfold η; positivity
    rcases le_or_gt η b with hsmall | hlarge
    · have hae : a ≤ η^2 := by
        unfold η
        rw [mul_pow,sq_sqrt hy.le,sq_sqrt ha'.le]
        exact le_mul_of_one_le_left ha'.le hy₁
      obtain ⟨E,hE,hlocal⟩ := h n ha hae hη hsmall
      obtain ⟨U,hU,hbU,hu⟩ := hlocal hf bf hs
      have hcap : High.Cap (runLaw M.toSamplerData n) U (B*η) := ⟨U,hU,hbU,fun _ => le_rfl⟩
      refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
        ((add_le_add hE (hcap.tail hd)).trans ((local_cost hA hB hD hN ha hy₁).trans
          (div_le_div_of_nonneg_right ?_ (by positivity)))))
      · rintro ω ⟨i,hi⟩
        by_cases hω : ω ∈ E
        · exact Or.inr (hi.trans (hu ω hω i))
        · exact Or.inl hω
      · unfold C
        linarith only [show 0 ≤ (F/b)^12 by positivity]
    · obtain ⟨U,hU,hbU,hu⟩ := hfull n hf bf
      have hcap : High.Cap (runLaw M.toSamplerData n) U F := ⟨U,hU,hbU,fun _ => le_rfl⟩
      have hle : F / (y * sqrt a) * sqrt y ≤ F/b := by
        rw [div_mul_eq_mul_div,div_le_div_iff₀ hd hb]
        apply (mul_le_mul_of_nonneg_left hlarge.le (by positivity : 0 ≤ F * sqrt y)).trans_eq
        unfold η
        rw [mul_assoc,← mul_assoc (sqrt y),mul_self_sqrt hy.le]
      refine (measureReal_mono ?_).trans ((hcap.tail hd).trans
        ((sixth (by positivity) hy hle).trans (div_le_div_of_nonneg_right ?_ (by positivity))))
      · rintro ω ⟨i,hi⟩
        exact hi.trans (hu ω i)
      · exact le_add_of_nonneg_left (by positivity)
  · refine measureReal_le_one.trans ((one_le_div (by positivity)).mpr ?_)
    exact (pow_le_one₀ hy.le hy₁.le).trans ((le_add_of_nonneg_right
      (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end ParticleReview.Shrinking
