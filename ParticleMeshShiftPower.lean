module

public import ParticleMeshGrid

/-! # A deterministic shift of a powered rank

For an exponent `p⁻¹ ≥ 1` the power map is Lipschitz on `[0, R + 1]`.
One fixed fraction `c` of a translation length `h ≤ 1` added to the powered rank
therefore moves the original rank by at most `h`, uniformly below the
cap `R`. -/

@[expose] public section
noncomputable section
open Real
namespace ParticleReview.Shrinking

/-- Mean value bound for a power with exponent at least one, obtained
from Bernoulli's inequality at the larger point. -/
theorem rpow_le_rpow_add_slope {q y b B : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y)
    (hyb : y ≤ b) (hbB : b ≤ B) :
    b ^ q ≤ y ^ q + q * B ^ (q - 1) * (b - y) := by
  rcases eq_or_lt_of_le (hy.trans hyb) with hb0 | hb
  · have hy0 : y = 0 := le_antisymm (hb0 ▸ hyb) hy
    subst hy0
    rw [← hb0]
    simp
  · have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hb q
    have hdiv : y / b * b = y := div_mul_cancel₀ y hb.ne'
    have hs : -1 ≤ y / b - 1 := by
      have : 0 ≤ y / b := div_nonneg hy hb.le
      linarith
    have hbern := one_add_mul_self_le_rpow_one_add hs hq
    have hone : 1 + (y / b - 1) = y / b := by ring
    rw [hone, Real.div_rpow hy hb.le, le_div_iff₀ hbq] at hbern
    have hsplit : b ^ q = b ^ (q - 1) * b := by
      rw [Real.rpow_sub_one hb.ne', div_mul_cancel₀ _ hb.ne']
    have hid : (1 + q * (y / b - 1)) * b ^ q
        = b ^ q - q * b ^ (q - 1) * (b - y) := by
      rw [hsplit]
      linear_combination (q * b ^ (q - 1)) * hdiv
    have hmono : b ^ (q - 1) ≤ B ^ (q - 1) :=
      Real.rpow_le_rpow hb.le hbB (by linarith)
    have hstep : q * b ^ (q - 1) * (b - y) ≤ q * B ^ (q - 1) * (b - y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmono (by linarith)) (by linarith)
    linarith

/-- A fixed fraction of a width `h ≤ 1` added below the cap `R` moves
the `p⁻¹` power by at most `h`. -/
theorem mesh_shift_power {p R : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hR : 1 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (y h : ℝ), 0 ≤ y → y ≤ R → 0 ≤ h → h ≤ 1 →
      (y + c * h) ^ (p⁻¹) ≤ y ^ (p⁻¹) + h := by
  have hq : 1 ≤ p⁻¹ := (one_le_inv₀ hp).mpr hp1
  have hB : (1:ℝ) ≤ (R + 1) ^ (p⁻¹ - 1) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hK : (1:ℝ) ≤ p⁻¹ * (R + 1) ^ (p⁻¹ - 1) := by
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ p⁻¹ * (R + 1) ^ (p⁻¹ - 1) :=
        mul_le_mul hq hB zero_le_one (by linarith)
  have hKpos : (0:ℝ) < p⁻¹ * (R + 1) ^ (p⁻¹ - 1) := lt_of_lt_of_le one_pos hK
  refine ⟨(p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹, inv_pos.mpr hKpos,
    inv_le_one_of_one_le₀ hK, ?_⟩
  intro y h hy hyR hh hh1
  have hc0 : 0 ≤ (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ := (inv_pos.mpr hKpos).le
  have hc1 : (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hch0 : 0 ≤ (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ * h := mul_nonneg hc0 hh
  have hch1 : (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ * h ≤ 1 := by
    calc (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ * h ≤ 1 * 1 :=
          mul_le_mul hc1 hh1 hh zero_le_one
      _ = 1 := one_mul 1
  have hmain := rpow_le_rpow_add_slope (q := p⁻¹)
    (y := y) (b := y + (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ * h) (B := R + 1)
    hq hy (by linarith) (by linarith)
  have hcancel : p⁻¹ * (R + 1) ^ (p⁻¹ - 1)
      * (y + (p⁻¹ * (R + 1) ^ (p⁻¹ - 1))⁻¹ * h - y) = h := by
    rw [add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
  rw [hcancel] at hmain
  exact hmain

end ParticleReview.Shrinking
