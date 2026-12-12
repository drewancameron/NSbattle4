module

public import BackwardSeries

/-! # Dependence of the backward response on its starting time -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- Moving the lower endpoint removes an interval for the first ordered
time. The remaining coordinates still lie in an ordered simplex. -/
theorem timeSimplex_real_volume_sdiff_le (k : ℕ) {s u t : ℝ} (hsu : s ≤ u) (hst : s ≤ t) :
    volume.real (timeSimplex (k+1) s t \ timeSimplex (k+1) u t) ≤
      (u-s) * ((t-s)^k / k.factorial) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  let R := Ioc s u ×ˢ timeSimplex k s t
  have hmeas : MeasurableSet R := measurableSet_Ioc.prod (measurableSet_timeSimplex k s t)
  have hvol := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0).measure_preimage
    hmeas.nullMeasurableSet
  have hsub : timeSimplex (k+1) s t \ timeSimplex (k+1) u t ⊆ e ⁻¹' R := by
    intro v hv
    have hm : StrictMono v := hv.1.1
    have hfirst : v 0 ≤ u := by
      by_contra! h
      exact hv.2 ⟨hm, fun i => ⟨h.trans_le (hm.monotone (Fin.zero_le i)), (hv.1.2 i).2⟩⟩
    change (v 0 ∈ Ioc s u) ∧ (fun i => v ((0 : Fin (k+1)).succAbove i)) ∈ timeSimplex k s t
    simp only [Fin.succAbove_zero]
    exact ⟨⟨(hv.1.2 0).1,hfirst⟩, hm.comp Fin.strictMono_succ, fun i => hv.1.2 _⟩
  have h := (measure_mono hsub (μ := volume)).trans_eq hvol
  rw [show volume R = volume (Ioc s u) * volume (timeSimplex k s t) from Measure.prod_prod ..] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_Ioc_lt_top.ne (timeSimplex_volume_lt_top _ _ _).ne) h
  rw [ENNReal.toReal_mul, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hsu)] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_le k hst) (sub_nonneg.mpr hsu))

/-- Uniform in position, the response is Lipschitz in its starting time for
each fixed terminal time. Its spatial test may be discontinuous. -/
theorem abs_backward_sub_le (M : Model d) {t : ℝ}
    (hreg : backwardRegular M t)
    (hunit : ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {s u : ℝ} (hs : s ∈ Icc 0 t) (hu : u ∈ Icc 0 t) (x : Point d) :
    |backward M s t f x - backward M u t f x| ≤ (2*C*Real.exp (2*t)) * |s-u| := by
  wlog hsu : s ≤ u generalizing s u
  · rw [abs_sub_comm, abs_sub_comm s u]
    exact this hu hs (le_of_not_ge hsu)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb x)
  have reg {v} (hv : v ∈ Icc 0 t) := hreg f hf ⟨C,hb⟩ v t hv.1 hv.2 le_rfl
  let term (v : ℝ) (k : ℕ) := backwardTerm M t f k v x
  have hsum {v} (hv : v ∈ Icc 0 t) : Summable (term v) := (reg hv).2.2.2.1 x
  have hdiff : Summable (fun k => term s k - term u k) := (hsum hs).sub (hsum hu)
  let B (k : ℕ) := (2*C*(u-s)) * ((2*t)^k / k.factorial)
  have hB : Summable B := (Real.summable_pow_div_factorial _).mul_left _
  have hterm (k : ℕ) : |term s (k+1) - term u (k+1)| ≤ B k := by
    have hsub : timeSimplex (k+1) u t ⊆ timeSimplex (k+1) s t :=
      fun v hv => ⟨hv.1,fun i => ⟨hsu.trans_lt (hv.2 i).1,(hv.2 i).2⟩⟩
    change |(∫ v in timeSimplex (k+1) s t, orderedResponse M v f x) -
      ∫ v in timeSimplex (k+1) u t, orderedResponse M v f x| ≤ _
    rw [← setIntegral_sdiff (measurableSet_timeSimplex _ _ _) ((reg hs).2.2.1 k x) hsub]
    have hbnd := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := timeSimplex (k+1) s t \ timeSimplex (k+1) u t) (f := fun v => orderedResponse M v f x)
      ((measure_mono sdiff_subset).trans_lt (timeSimplex_volume_lt_top (k+1) s t))
      (fun v hv => abs_orderedResponse_le_of_surface_unit M hunit hs.1 hv.1 hb x)
    apply hbnd.trans
    apply (mul_le_mul_of_nonneg_left (timeSimplex_real_volume_sdiff_le k hsu hs.2) (by positivity : 0 ≤ 2^(k+1)*C)).trans
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hs.2) (sub_le_self t hs.1) k
    calc
      _ ≤ 2^(k+1)*C*((u-s)*(t^k/k.factorial)) := by gcongr
      _ = B k := by dsimp [B]; rw [mul_pow]; ring
  change |(∑' k, term s k) - ∑' k, term u k| ≤ _
  rw [← (hsum hs).tsum_sub (hsum hu), hdiff.tsum_eq_zero_add]
  change |(f x - f x) + _| ≤ _
  rw [sub_self, zero_add, abs_of_nonpos (sub_nonpos.mpr hsu)]
  apply (tsum_of_norm_bounded (f := fun k => term s (k+1) - term u (k+1)) hB.hasSum hterm).trans_eq
  dsimp only [B]
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  ring

end NestedSampling
