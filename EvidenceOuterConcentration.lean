module

public import EvidenceAuxiliaryPairs

/-! # Outer Monte Carlo error at fixed calibration (scalar C1, 68–69) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling.EvidenceAuxiliary
open EvidenceBounds
variable {A : Type*} [MeasurableSpace A] {N J : ℕ}

omit [MeasurableSpace A] in
theorem abs_average_le (hN : 0 < N) {f : A → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (p : Fin N → A) : |average N f p| ≤ B := by
  rw [average, abs_div, abs_of_pos (show (0:ℝ) < N by positivity),
    div_le_iff₀ (by positivity : (0:ℝ) < N)]
  simpa [nsmul_eq_mul, mul_comm] using (Finset.abs_sum_le_sum_abs
    (fun i => f (p i)) Finset.univ).trans (Finset.sum_le_sum (fun i _ => hb (p i)))

private theorem average_bb (hN : 0 < N) {f : A → ℝ} (hf : BB f) : BB (average N f) := by
  obtain ⟨B,hb⟩ := hf.bound
  exact ⟨(Finset.measurable_sum _ (fun i _ => hf.meas.comp (measurable_pi_apply i))).div_const _,
    B, abs_average_le hN hb⟩

omit [MeasurableSpace A] in
theorem sampleVariance_eq_moments (hN : 1 < N) (f : A → ℝ) (p : Fin N → A) :
    sampleVariance N f p = (N : ℝ) / (N-1) *
      (average N (fun x => f x ^ 2) p - average N f p ^ 2) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn0 : (N : ℝ) ≠ 0 := by linarith
  have hn1 : (N : ℝ) - 1 ≠ 0 := by linarith
  simp only [sampleVariance, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, average]
  field_simp
  ring

theorem sampleVariance_bb (hN : 1 < N) {f : A → ℝ} (hf : BB f) :
    BB (sampleVariance N f) := by
  have hn : 0 < N := by omega
  have h := average_bb hn hf
  rw [show sampleVariance N f = _ from funext (sampleVariance_eq_moments hN f)]
  simpa only [sq] using (BB.const ((N:ℝ)/(N-1))).mul
    ((average_bb hn (hf.mul hf)).sub (h.mul h))

private theorem square_diff_integrable (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : BB f) :
    Integrable (fun p => (f p.1 - f p.2)^2) (μ.prod μ) := by
  obtain ⟨hm,B,hB⟩ := (hf.comp (measurable_fst (β := A))).sub (hf.comp measurable_snd)
  exact (MemLp.of_bound (p := 2) hm.aestronglyMeasurable B (ae_of_all _ hB)).integrable_sq

/-- Independent copies remove the centering constant. The Bessel multiplier
is retained before bounding its square by four. -/
private theorem sampleVariance_compare (μ : Measure A) [IsProbabilityMeasure μ]
    {U V Z : A → ℝ} (hU : BB U) (hV : BB V) (hZ : BB Z)
    {B c : ℝ} (hB : ∀ x, |U x| ≤ B) (hc : |c| ≤ 2)
    (he : ∀ x, Z x = c * (V x - U x ^ 2)) :
    variance Z μ ≤ 8 * variance V μ + 32 * B^2 * variance U μ := by
  have hp (x y : A) : (Z x - Z y)^2 ≤
      8 * (V x - V y)^2 + 32 * B^2 * (U x - U y)^2 := by
    have hc2 : c^2 ≤ 4 := by nlinarith [sq_abs c, abs_nonneg c]
    have hu : (U x + U y)^2 ≤ 4 * B^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add (hB x) (hB y))) 2
      rw [sq_abs] at h
      linarith
    let v := V x - V y
    let u := (U x + U y) * (U x - U y)
    have hu' : u^2 ≤ 4 * B^2 * (U x - U y)^2 := by
      rw [show u = _ from rfl, mul_pow]
      exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    rw [show Z x - Z y = c * (v-u) by rw [he, he]; unfold v u; ring, mul_pow]
    refine (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans ?_
    change 4 * (v-u)^2 ≤ 8 * v^2 + _
    nlinarith [sq_nonneg (v+u)]
  rw [← half_pair μ hZ, ← half_pair μ hV, ← half_pair μ hU]
  have hi := (square_diff_integrable μ hV).const_mul 8
  have hj := (square_diff_integrable μ hU).const_mul (32*B^2)
  have h := integral_mono (square_diff_integrable μ hZ) (hi.add hj) (fun p => hp p.1 p.2)
  simp only [Pi.add_apply, integral_add hi hj, integral_const_mul] at h
  linarith

/-- C1 (68). The right side is uniform in both the fitted law and the response. -/
theorem variance_sampleVariance_le (hN : 1 < N) (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    variance (sampleVariance N f) (Measure.pi fun _ : Fin N => μ) ≤ 40 * B^4 / N := by
  have hn : 0 < N := by omega
  have hn2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc : |(N:ℝ)/(N-1)| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)), div_le_iff₀ (by linarith)]
    linarith
  have hf' : BB f := ⟨hf,B,hB⟩
  have h2 : BB (fun x => f x ^ 2) := by simpa only [sq] using hf'.mul hf'
  refine (sampleVariance_compare _ (average_bb hn hf') (average_bb hn h2)
    (sampleVariance_bb hN hf') (abs_average_le hn hB) hc (sampleVariance_eq_moments hN f)).trans ?_
  rw [(average_moments μ hn h2).2, (average_moments μ hn hf').2]
  have hu : variance f μ ≤ B^2 := by
    have h := variance_le_sq_of_bounded (μ := μ) (ae_of_all _ fun x => abs_le.mp (hB x))
      hf.aemeasurable
    convert h using 1
    ring
  have hv : variance (fun x => f x ^ 2) μ ≤ (B^2)^2 := by
    have hh (x) : f x ^ 2 ∈ Icc (-(B^2)) (B^2) :=
      ⟨by nlinarith [sq_nonneg (f x), sq_nonneg B],
        by simpa using pow_le_pow_left₀ (abs_nonneg _) (hB x) 2⟩
    convert variance_le_sq_of_bounded (μ := μ) (ae_of_all _ hh) h2.meas.aemeasurable using 1
    ring
  calc
    _ ≤ 8 * ((N:ℝ)⁻¹ * (B^2)^2) + 32 * B^2 * ((N:ℝ)⁻¹ * B^2) := by gcongr
    _ = _ := by ring

private theorem pair_probability {H : ℝ} (hH : 0 < H)
    (κ : Kernel ℝ A) [IsMarkovKernel κ] : IsProbabilityMeasure (pairLaw H κ) := by
  have : IsProbabilityMeasure (cond (volume : Measure ℝ) (Ioo 0 H)) :=
    cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Ioo, hH])
      (by simp [Real.volume_Ioo])
  unfold pairLaw
  infer_instance

private def pairSquare (R : ℝ × A → ℝ) (p : ℝ × A × A) :=
  (R (p.1,p.2.1) - R (p.1,p.2.2))^2

private theorem pairSquare_bb {R : ℝ × A → ℝ} (h : BB R) : BB (pairSquare R) := by
  have hu : BB (fun p : ℝ × A × A => R (p.1,p.2.1) - R (p.1,p.2.2)) :=
    (h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (h.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  change BB (fun p : ℝ × A × A => (R (p.1,p.2.1) - R (p.1,p.2.2))^2)
  simpa only [sq] using hu.mul hu

omit [MeasurableSpace A] in
private theorem innovation_eq (H : ℝ) (J : ℕ) (R : ℝ × A → ℝ) :
    innovation H J R = fun p => H / 2 * average J (pairSquare R) p := by
  funext p
  unfold innovation average pairSquare
  ring

theorem innovation_bb (H : ℝ) (hJ : 0 < J) {R : ℝ × A → ℝ} (h : BB R) :
    BB (innovation H J R) := by
  rw [innovation_eq]
  exact (BB.const (H/2)).mul (average_bb hJ (pairSquare_bb h))

/-- C1 (69), using the range [0,4B²] of the squared difference for the
two draws at a common time. -/
theorem variance_innovation_le {H : ℝ} (hH : 0 ≤ H) (hJ : 0 < J)
    (κ : Kernel ℝ A) [IsMarkovKernel κ] {R : ℝ × A → ℝ} (h : Measurable R)
    {B : ℝ} (hB : ∀ x, |R x| ≤ B) :
    variance (innovation H J R) (Measure.pi fun _ : Fin J => pairLaw H κ) ≤
      H^2 * B^4 / J := by
  rcases hH.eq_or_lt with h0 | hp
  · subst H
    rw [innovation_eq, variance_const_mul]
    simp
  have := pair_probability hp κ
  have hd := pairSquare_bb (R := R) ⟨h,B,hB⟩
  have hu (p) : pairSquare R p ∈ Icc 0 (4*B^2) := by
    refine ⟨sq_nonneg _, ?_⟩
    have he := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hB (p.1,p.2.1)) (hB (p.1,p.2.2)))) 2
    rw [sq_abs] at he
    unfold pairSquare
    linarith
  have hv := variance_le_sq_of_bounded (μ := pairLaw H κ) (ae_of_all _ hu) hd.meas.aemeasurable
  rw [innovation_eq, variance_const_mul, (average_moments _ hJ hd).2]
  calc
    _ ≤ (H/2)^2 * ((J:ℝ)⁻¹ * ((4*B^2-0)/2)^2) := by gcongr
    _ = _ := by ring

private theorem tail_of_variance {μ : Measure A} [IsProbabilityMeasure μ] {f : A → ℝ}
    (hf : BB f) {v : ℝ} (hv : variance f μ ≤ v) {ε : ℝ} (hε : 0 < ε) :
    μ {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤ ENNReal.ofReal (v / ε^2) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hi : MemLp f 2 μ := .of_bound hf.meas.aestronglyMeasurable B (ae_of_all _ hB)
  exact (meas_ge_le_variance_div_sq hi hε).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _)))

/-- C1 (68) as a uniform finite-sample tail about the noisy population variance. -/
theorem sampleVariance_tail_le (hN : 1 < N) (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N => μ) {p | ε ≤ |sampleVariance N f p - variance f μ|} ≤
      ENNReal.ofReal (40 * B^4 / N / ε^2) := by
  have h : BB f := ⟨hf,B,hB⟩
  have ht := tail_of_variance (sampleVariance_bb hN h) (variance_sampleVariance_le hN μ hf hB) hε
  rw [sampleVariance_unbiased hN μ h] at ht
  exact ht

/-- C1 (69) as a uniform finite-sample tail about the integrated noisy
variance. At zero horizon the statistic and its center both vanish. -/
theorem innovation_tail_le {H : ℝ} (hH : 0 ≤ H) (hJ : 0 < J)
    (κ : Kernel ℝ A) [IsMarkovKernel κ] {R : ℝ × A → ℝ} (h : Measurable R)
    {B : ℝ} (hB : ∀ x, |R x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin J => pairLaw H κ)
      {p | ε ≤ |innovation H J R p - ∫ s in Ioo 0 H, variance (fun x => R (s,x)) (κ s)|} ≤
      ENNReal.ofReal (H^2 * B^4 / J / ε^2) := by
  rcases hH.eq_or_lt with h0 | hp
  · subst H
    simp [innovation, not_le.mpr hε]
  have := pair_probability hp κ
  have hr : BB R := ⟨h,B,hB⟩
  have ht := tail_of_variance (innovation_bb H hJ hr) (variance_innovation_le hp.le hJ κ h hB) hε
  rw [innovation_mean hp.le hJ κ hr] at ht
  exact ht

end NestedSampling.EvidenceAuxiliary
