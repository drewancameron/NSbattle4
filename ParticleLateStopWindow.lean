module

public import ParticleLateStopSource

/-! # Cutoff choice for a power rate on small marks

Write R for root population and b for the target remaining fraction.
With tolerated root-population error D A^γ, take A = 4b + (2D/R)^(1/(1−γ)).
This gives the mass margins required by the physical comparison even when
the tolerance is much smaller than any fixed negative power of population.
-/

@[expose] public section
noncomputable section
open Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {γ D : ℝ} {b : ℕ → ℝ}

private theorem mass_bounds {x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (hg : 0 ≤ γ) (hγ : γ < 1) (hD : 0 < D) :
    let A := 4*x + (2*D / R)^((1-γ)⁻¹)
    0 < A ∧ 2*x ≤ A ∧ 2*D ≤ R * A^(1-γ) ∧
    x + D * A^γ / R ≤ A ∧ A/2 ≤ 2*x + D * A^γ / R := by
  intro A
  let L := (2*D / R)^((1-γ)⁻¹)
  have hl : 0 < L := by unfold L; positivity
  have ha : L ≤ A := le_add_of_nonneg_left (by positivity)
  have hp := hl.trans_le ha
  have he : L^(1-γ) = 2*D / R := rpow_inv_rpow (by positivity) (sub_pos.mpr hγ).ne'
  have hlarge : 2*D ≤ R * A^(1-γ) :=
    (div_le_iff₀' hR).mp (he.symm.trans_le (rpow_le_rpow hl.le ha (sub_pos.mpr hγ).le))
  have h1 : D * A^γ / R ≤ A/2 := by
    have h := mul_le_mul_of_nonneg_right hlarge (rpow_nonneg hp.le γ)
    rw [mul_assoc R,← rpow_add hp,sub_add_cancel,rpow_one] at h
    rw [div_le_iff₀ hR]
    linarith only [h]
  have h2 : L/2 ≤ D * A^γ / R := by
    have h : L = (2*D/R) * L^γ := by
      rw [← he,← rpow_add hl,sub_add_cancel,rpow_one]
    have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow hl.le ha hg)
      (show 0 ≤ 2*D/R by positivity)
    rw [← h,div_mul_eq_mul_div,le_div_iff₀ hR] at hh
    rw [le_div_iff₀ hR]
    linarith only [hh]
  have heq : A = 4*x + L := rfl
  exact ⟨hp,by linarith only [hx,hl,heq],hlarge,by linarith only [hx,hl,heq,h1],
    by linarith only [heq,h2]⟩

theorem stop_cut_window (hb : ∀ n, 0 < b n) (hl : Tendsto b atTop (𝓝 0))
    (hg : 0 ≤ γ) (hγ : γ < 1) (hD : 0 < D) :
    ∃ A : ℕ → ℝ, Tendsto A atTop (𝓝 0) ∧
      Tendsto (fun n => b n / (D * (A n)^γ)) atTop (𝓝 0) ∧
      ∀ n, 0 < A n ∧ 2*b n ≤ A n ∧ 2*D ≤ sqrt (population n) * (A n)^(1-γ) ∧
        b n + D * (A n)^γ / sqrt (population n) ≤ A n ∧
        A n / 2 ≤ 2 * b n + D * (A n)^γ / sqrt (population n) := by
  let R := fun n => sqrt (population n)
  let A := fun n => 4 * b n + (2*D / R n)^((1-γ)⁻¹)
  have hR : Tendsto R atTop atTop := tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
  have ha : Tendsto A atTop (𝓝 0) := by
    have ht := stop_rpow_zero (hR.const_div_atTop (2*D)) (inv_pos.mpr (sub_pos.mpr hγ))
    simpa only [mul_zero,zero_add] using (hl.const_mul 4).add ht
  have h n := mass_bounds (hb n) (show 0 < R n by unfold R population; positivity) hg hγ hD
  refine ⟨A,ha,?_,h⟩
  have ht := (stop_rpow_zero ha (sub_pos.mpr hγ)).div_const D
  rw [zero_div] at ht
  apply squeeze_zero _ _ ht
  · intro n
    have ha' : 0 < A n := (h n).1
    exact (div_pos (hb n) (by positivity)).le
  intro n
  have ha' : 0 < A n := (h n).1
  have hh : 2 * b n ≤ A n := (h n).2.1
  rw [rpow_sub ha',rpow_one,div_div,mul_comm D]
  exact div_le_div_of_nonneg_right (by linarith [hb n]) (by positivity)

end ParticleReview.Shrinking
