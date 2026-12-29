module

public import ParticleBandDriftRegion
import ParticleLateTransferChar

/-! # Mean absolute errors for deterministic marks in an inner cut

Use the localized recursion on the prefix region. The complement has
probability of order one over population, paid here by the square of
the common envelope. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
open Peak
variable {d : ℕ} {M : Model d} {J n : ℕ} {a : ℕ → ℝ}

theorem Peak.integral_sq_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} {B : ℝ} (h : MemLp U 2 μ) (hb : lpNorm U 2 μ ≤ B) :
    (∫ ω, (U ω)^2 ∂μ) ≤ B^2 := by
  have he : (lpNorm U 2 μ)^2 = ∫ ω, (U ω)^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow,← one_div,Real.norm_eq_abs,
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (U ω))]
  exact he.ge.trans (pow_le_pow_left₀ lpNorm_nonneg hb 2)

theorem Peak.live_mark (M : Model d) (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ i ≤ completed n J,
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
        (∀ x, a n ≤ M.mass x → f x = 0) →
        (∫ ω, |(RefreshSchedule.gaussian M).liveMean n ω i f -
          (∫ x, f x ∂M.prior) / remainingWeight n i| ∂runLaw M.toSamplerData n) ≤
            B * sqrt (a n / population n) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨B,hB,hb⟩ := envelope M J ha hs
  obtain ⟨P,hP,hp⟩ := local_prefix M J
  refine ⟨exp J*(P+2*B^2),by positivity,?_⟩
  have hr : 0 < r J := exp_pos _
  filter_upwards [hb,large_cut hs,ha.sqrt.eventually_le_const
    (show sqrt 0 < r J/2 by rw [sqrt_zero]; positivity)] with n h hn hη
  obtain ⟨U,hU,hU',hE,_⟩ := h
  let N := population n
  let R := sqrt N
  let μ := runLaw M.toSamplerData n
  have hn' : 0 < N := by unfold N population; positivity
  have hR : 0 < R := by unfold R; positivity
  have ht : 0 < a n := hn.1
  have he := sq_sqrt ht.le
  have hm : 1/N ≤ a n := hn.2
  have hco : 1/N ≤ sqrt (a n / N) := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [sq_sqrt (by positivity),sq,mul_one_div]
    exact div_le_div_of_nonneg_right hm hn'.le
  intro i hi f hf bf sf
  obtain ⟨V,hV,hV',hv⟩ := hp ht he.ge (sqrt_pos.mpr ht) hη (hm.trans_eq he.symm) hE hf bf sf
  let v := remainingWeight n i
  let m := ∫ x, f x ∂M.prior
  have hv' : 0 < v := exp_pos _
  have hle (ω) : |S.liveMean n ω i f - m/v| ≤ exp J * (‖V ω‖/R + 2*(U ω)^2/N) := by
    rw [← inv_mul_le_iff₀ (exp_pos _),← exp_neg]
    apply (mul_le_mul_of_nonneg_right (prefix_volume n hi) (abs_nonneg _)).trans
    change v * _ ≤ _
    rw [← abs_of_pos hv',← abs_mul,abs_of_pos hv',mul_sub,mul_div_cancel₀ _ hv'.ne']
    rcases lt_or_ge (U ω) R with hω|hω
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀' hR]
      have h := hv ω hω i hi
      rw [(Small.before_cut (hE ω hω i hi).1 sf).1] at h
      exact h.trans (le_abs_self _)
    · apply le_add_of_nonneg_of_le (by positivity)
      have h1 : |m| ≤ 1 := by
        simpa [m] using norm_integral_le_of_norm_le_const (μ := M.prior) (f := f)
          (ae_of_all _ bf)
      have h2 : |v * S.liveMean n ω i f| ≤ 1 := by
        rw [abs_mul,abs_of_pos hv']
        exact (mul_le_of_le_one_left (abs_nonneg _) (Small.weight_one ..)).trans (abs_liveMean S bf n ω i)
      apply ((abs_sub ..).trans (add_le_add h2 h1)).trans
      rw [le_div_iff₀ hn']
      have hs' := pow_le_pow_left₀ hR.le hω 2
      rw [show R^2 = N from sq_sqrt hn'.le] at hs'
      linarith
  have hI := (((hV.integrable (by norm_num)).norm.div_const R).add
    ((hU.integrable_sq.const_mul 2).div_const N)).const_mul (exp J)
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hI
    (ae_of_all _ hle)).trans
  change (∫ ω, exp J * (‖V ω‖/R + 2*(U ω)^2/N) ∂μ) ≤ _
  rw [integral_const_mul,integral_add ((hV.integrable (by norm_num)).norm.div_const R)
    ((hU.integrable_sq.const_mul 2).div_const N),integral_div,integral_div,integral_const_mul,
    mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply add_le_add
  · rw [sqrt_div ht.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((late_integral_norm_le hV).trans hV') hR.le
  · apply le_trans _ (mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 2*B^2))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (integral_sq_bound hU hU') zero_le_two) hn'.le

theorem band_live_error (M : Model d) (J : ℕ) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ i ≤ completed n J,
      (∫ ω, |(RefreshSchedule.gaussian M).liveMean n ω i (rankMark M (a n)) -
        a n / remainingWeight n i| ∂runLaw M.toSamplerData n) ≤ B * sqrt (a n / population n) := by
  obtain ⟨B,hB,hb⟩ := live_mark M J ha hs
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,large_cut hs,ha.eventually_lt_const zero_lt_one] with n h hn ht
  intro i hi
  have hh := h i hi (rankMark_measurable M (a n)) (rankMark_bound M (a n))
    (fun _ hx => ite_eq_right hx.not_gt)
  rwa [integral_rankMark M ⟨hn.1.le,ht.le⟩] at hh

end ParticleReview.Shrinking
