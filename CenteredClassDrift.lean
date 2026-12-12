module

public import CutoffTimeStrip
public import ExactCutoffCenter

/-! # The local drift inequality behind G4.28 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d : ℕ}

/-- Strict cuts differ precisely on their half-open mass strip. -/
theorem abs_prior_cutTest_sub_le_strip (M : Model d) (a b : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |(∫ x, cutTest M a f x ∂M.prior) - ∫ x, cutTest M b f x ∂M.prior| ≤
      ∫ x in M.mass ⁻¹' Ico (min a b) (max a b), |f x| ∂M.prior := by
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hc (c : ℝ) : Integrable (cutTest M c f) M.prior :=
    hi.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hs := M.measurable_mass (measurableSet_Ico (a := min a b) (b := max a b))
  rw [← integral_sub (hc a) (hc b), ← integral_indicator hs, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.abs.indicator hs) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases ha : M.mass x < a <;> by_cases hb : M.mass x < b <;>
    simp [cutTest, ha, hb, indicator, lt_max_iff, min_le_iff,
      show a ≤ M.mass x ↔ ¬M.mass x < a from not_lt.symm,
      show b ≤ M.mass x ↔ ¬M.mass x < b from not_lt.symm]

private theorem abs_fluidLiveMean_le_bound (M : Model d) {s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |fluidLiveMean M s f| ≤ B := by
  have hr : 0 < r s := exp_pos _
  rw [fluidLiveMean_eq_setIntegral, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have hm := prior_mass_cut M (a := r s) ⟨hr.le,exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  exact (norm_setIntegral_le_of_norm_le_const (f := f) (C := B) (measure_lt_top _ _)
    (fun x _ => hb x)).trans_eq (by rw [hm])

theorem abs_fluidLiveMean_time_sub_le (M : Model d) {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |fluidLiveMean M u f - fluidLiveMean M s f| ≤ 2 * B * (s-u) := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hr : 0 < r u := exp_pos _
  have hr' : 0 < r s := exp_pos _
  have hle : r s ≤ r u := exp_le_exp.mpr (neg_le_neg hus)
  have hgap : r u - r s ≤ r u * (s-u) := by
    have he : r s = r u * exp (-(s-u)) := by unfold r; rw [← exp_add]; ring_nf
    rw [he, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_le_exp_neg (s-u)]) hr.le
  have hc := abs_prior_cutTest_sub_le_strip M (r u) (r s) hf hb
  rw [min_eq_right hle,max_eq_left hle] at hc
  have hm : M.prior.real (M.mass ⁻¹' Ico (r s) (r u)) ≤ r u - r s := by
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    simp [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hle)]
  have hstrip := (norm_setIntegral_le_of_norm_le_const (μ := M.prior)
    (s := M.mass ⁻¹' Ico (r s) (r u)) (f := fun x => |f x|) (C := B)
    (measure_lt_top _ _) (fun x _ => by simpa using hb x)).trans
      (mul_le_mul_of_nonneg_left hm hB)
  have he : r u * (fluidLiveMean M u f - fluidLiveMean M s f) =
      ((∫ x, cutTest M (r u) f x ∂M.prior) - ∫ x, cutTest M (r s) f x ∂M.prior) -
        (r u-r s) * fluidLiveMean M s f := by
    unfold fluidLiveMean
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr, ← abs_mul, he, abs_of_pos hr]
  have ht := mul_le_mul_of_nonneg_left (abs_fluidLiveMean_le_bound M (hu.trans hus) hb)
    (sub_nonneg.mpr hle)
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [Real.norm_eq_abs] at hstrip
  linarith only [ht, hc.trans ((le_abs_self _).trans hstrip), mul_le_mul_of_nonneg_left hgap hB]

theorem abs_fluidRecordMean_time_sub_le (M : Model d) {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |fluidRecordMean M s f - fluidRecordMean M u f| ≤ B * (s-u) := by
  let F := fun t => fluidLiveMean M t (replacementTest M (r t) f)
  have hi : IntervalIntegrable F volume 0 u := intervalIntegrable_fluidInflow M hu hf hb
  have hj : IntervalIntegrable F volume 0 s := intervalIntegrable_fluidInflow M (hu.trans hus) hf hb
  rw [fluidRecordMean_eq_prior_add_inflow M (hu.trans hus) hf hb,
    fluidRecordMean_eq_prior_add_inflow M hu hf hb, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals hi (hi.symm.trans hj),
    add_sub_cancel_left, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq
  · rw [abs_of_nonneg (sub_nonneg.mpr hus)]
  · intro t ht
    rw [uIoc_of_le hus] at ht
    exact abs_fluidLiveMean_le_bound M (hu.trans ht.1.le) (abs_iterate_attemptTest_le M _ _ hb)

private theorem grid_center_error (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let q := currentMass M n ω k
    let u := (k:ℝ)/N
    let Q := scaledCurrentCutoffGrid M n H ω
    sqrt N * |fluidRecordMean M u (cutTest M q (replacementTest M q f)) - fluidLiveMean M u f| ≤
      sqrt N * cutoffStripMean M n ω f k + B * (exp (2*H) * Q^2 / (2*sqrt N)) := by
  intro N k q u Q
  have hB := (abs_nonneg _).trans (hb 0)
  have hN : 0 < N := by unfold N population; positivity
  have hroot := sqrt_pos.mpr hN
  have hu : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hQ : sqrt N * |q - r u| ≤ Q :=
    le_ciSup (f := fun i : Fin (completed n H + 1) =>
      sqrt N * |currentMass M n ω i - r ((i.val:ℝ) / N)|)
      (finite_range _).bddAbove ⟨k,Nat.lt_succ_of_le hk⟩
  have hquad : sqrt N * ((q - r u)^2 / (2 * (r u)^2) * B) ≤
      B * (exp (2*H) * Q^2 / (2*sqrt N)) := by
    have hq := pow_le_pow_left₀ (by positivity) hQ 2
    have he : exp (2*u) ≤ exp (2*H) := exp_le_exp.mpr (by linarith [hs.2])
    calc
      _ = B * (exp (2*u) * (sqrt N * |q-r u|)^2 / (2*sqrt N)) := by
        rw [r, exp_neg, two_mul u, exp_add, mul_pow, sq_abs]
        field_simp
      _ ≤ _ := by gcongr
  let J := fun a => (r u)⁻¹ * (∫ x, cutTest M a f x ∂M.prior)
  have hj : |J q - fluidLiveMean M u f| ≤ cutoffStripMean M n ω f k := by
    have hr : 0 < r u := exp_pos _
    have he : fluidLiveMean M u f = J (r u) := by unfold J fluidLiveMean; ring
    rw [he]
    unfold J
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (abs_prior_cutTest_sub_le_strip M q (r u) hf hb)
      (inv_pos.mpr hr).le
  have h := abs_fluidRecordMean_inflow_sub_prior_le M u (currentMass_bounds M n ω k).2 hf hb
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (J q) _) hroot.le).trans
  rw [mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hj hroot.le)
    ((mul_le_mul_of_nonneg_left h hroot.le).trans hquad)

/-- G4.28 before the time integral. The actual strip remains inside the
integral for each fixed test. The other three cell errors cost 2B/√N each. -/
theorem abs_recordPredictiveDrift_centered_le (M : Model d) (n : ℕ)
    (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let q := currentMass M n ω k
    let Q := scaledCurrentCutoffGrid M n H ω
    let α := historicalAtomMaximum M n ⌈N*H⌉₊ ω
    |recordPredictiveDrift M H n ω s f| ≤
      |centeredRecord M n ω s (cutTest M q (replacementTest M q f))| +
      sqrt N * cutoffStripMean M n ω f k +
      B * (exp (2*H) * Q^2 / (2*sqrt N) + sqrt N * α + 6 / sqrt N) := by
  intro N k q Q α
  let u := (k:ℝ)/N
  let P := replacementTest M q f
  let g := cutTest M q P
  let L := liveMean M.toSamplerData n ω k P
  let S := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f
  have hB := (abs_nonneg _).trans (hb 0)
  have hN : 0 < N := by unfold N population; positivity
  have hroot := sqrt_pos.mpr hN
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hP : Measurable P := measurable_iterate_attemptTest M q M.T hf
  have bP : ∀ x, |P x| ≤ B := abs_iterate_attemptTest_le M q M.T hb
  have hg : Measurable g := hP.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have bg (x) : |g x| ≤ B := by by_cases h : M.mass x < q <;> simp [g,cutTest,h,bP,hB]
  have hS : |S-L| ≤ 2*B/N := abs_survivorBirthMean_sub_liveReplacement_borel M n ω k hf hb
  have hk : k ≤ ⌈N*H⌉₊ := (Nat.floor_le_ceil _).trans
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left hs.2 hN.le))
  have hL : |L-recordAt M n ω u g| ≤ α*B := by
    have he : recordAt M n ω u g = recordMean M n ω k g := by
      have h : population n * u = k := by change N * ((k:ℝ) / N) = k; field_simp
      simp [recordAt, completed, h]
    rw [he,show L = _ from liveMean_eq_recordMean_cut_add_boundary M n ω k P, add_sub_cancel_left]
    exact (abs_live_boundary_le_record_atom M n ω k q bP).trans
      (mul_le_mul_of_nonneg_right (recordMean_le_historicalAtomMaximum M n _ ω hk q) hB)
  have hA := abs_recordAt_sub_le M n ω hu hus bg
  have hν := abs_fluidRecordMean_time_sub_le M hu hus hg bg
  have hπ := abs_fluidLiveMean_time_sub_le M hu hus hf hb
  have htot : |S-fluidLiveMean M s f| ≤ |recordAt M n ω s g-fluidRecordMean M s g| +
      |fluidRecordMean M u g-fluidLiveMean M u f| + α*B + 6*B/N := by
    have hmesh' := mul_le_mul_of_nonneg_left hmesh hB
    rw [mul_one_div] at hmesh'
    have h₁ := abs_sub_le S L (fluidLiveMean M s f)
    have h₂ := abs_sub_le L (recordAt M n ω u g) (fluidLiveMean M s f)
    have h₃ := abs_sub_le (recordAt M n ω u g) (recordAt M n ω s g) (fluidLiveMean M s f)
    rw [abs_sub_comm (recordAt M n ω u g) (recordAt M n ω s g)] at h₃
    have h₄ := abs_sub_le (recordAt M n ω s g) (fluidRecordMean M s g) (fluidLiveMean M s f)
    have h₅ := abs_sub_le (fluidRecordMean M s g) (fluidRecordMean M u g) (fluidLiveMean M s f)
    have h₆ := abs_sub_le (fluidRecordMean M u g) (fluidLiveMean M u f) (fluidLiveMean M s f)
    simp only [div_eq_mul_inv] at hS hmesh' ⊢
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hS,hL,hA,hν,hπ,hmesh']
  have hcenter : sqrt N * |fluidRecordMean M u g-fluidLiveMean M u f| ≤
      sqrt N * cutoffStripMean M n ω f k + B * (exp (2*H) * Q^2 / (2*sqrt N)) :=
    grid_center_error M n ω hs hf hb
  have hcell : sqrt N * (6*B/N) = B*(6/sqrt N) := by
    field_simp
    rw [sq_sqrt hN.le]
    ring
  have hXi : |centeredRecord M n ω s g| = sqrt N * |recordAt M n ω s g-fluidRecordMean M s g| := by
    rw [centeredRecord,abs_mul,abs_of_pos hroot]
  apply le_trans (b := sqrt N * |S-fluidLiveMean M s f|)
  · rw [recordPredictiveDrift]
    split
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_pos hroot]
  change _ ≤ |centeredRecord M n ω s g| + _ + _
  rw [hXi]
  linarith only [mul_le_mul_of_nonneg_left htot hroot.le,hcell,hcenter]

end NestedSampling
