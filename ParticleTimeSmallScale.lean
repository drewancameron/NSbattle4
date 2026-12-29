module

public import ParticleTimeClosureDefs

/-! # Matching the logarithmic scales below the population mesh

The mass entering the rank table differs from the physical ratio by a factor
of evidence. More generally any multiplier converging to a positive constant
leaves the asymptotic scale unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure

def smallScale (u : ℝ) : ℝ := 1 + max 0 (Real.log (1/u))

theorem smallScale_pos (u : ℝ) : 0 < smallScale u :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (le_max_left ..))

theorem smallScale_atTop {u : ℕ → ℝ} (hu : ∀ n, 0 < u n) (hz : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => smallScale (u n)) atTop atTop := by
  have h : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hu⟩
  have hi : Tendsto (fun n => 1 / u n) atTop atTop :=
    h.inv_tendsto_nhdsGT_zero.congr fun n => (one_div _).symm
  exact tendsto_atTop_mono (fun n => (le_max_right ..).trans
    (le_add_of_nonneg_left zero_le_one)) (Real.tendsto_log_atTop.comp hi)

private theorem smallScale_eq {u : ℝ} (hu : 0 < u) (hle : u ≤ 1) :
    smallScale u = 1 - Real.log u := by
  rw [smallScale,one_div,Real.log_inv,max_eq_right
    (neg_nonneg.mpr (Real.log_nonpos hu.le hle)),sub_eq_add_neg]

/-- The mass multiplier may itself vary along the selected rows. -/
theorem smallScale_ratio {u v : ℕ → ℝ} {a : ℝ} (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hz : Tendsto v atTop (𝓝 0)) (ha : 0 < a)
    (hr : Tendsto (fun n => u n / v n) atTop (𝓝 a)) :
    Tendsto (fun n => smallScale (u n) / smallScale (v n)) atTop (𝓝 1) := by
  have hz' : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero] using (hr.mul hz).congr
      (f₂ := u) (fun n => div_mul_cancel₀ _ (hv n).ne')
  have hd := ((hr.log ha.ne').div_atTop (smallScale_atTop hv hz)).const_sub 1
  rw [sub_zero] at hd
  refine hd.congr' ?_
  filter_upwards [hz'.eventually_le_const zero_lt_one,hz.eventually_le_const zero_lt_one]
    with n hun hvn
  rw [← div_self (smallScale_pos (v n)).ne', ← sub_div,Real.log_div (hu n).ne' (hv n).ne']
  congr 1
  rw [smallScale_eq (hu n) hun,smallScale_eq (hv n) hvn]
  ring

end ParticleReview.Shrinking.TimeClosure
