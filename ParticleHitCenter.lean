module

public import ParticleHit
public import CenteredClassDrift

/-! # Deterministic errors for the first-clearance comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d}

theorem abs_fluidLiveMean (M : Model d) {s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |fluidLiveMean M s f| ≤ B := by
  have hr : 0 < r s := Real.exp_pos _
  rw [fluidLiveMean_eq_setIntegral, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  have hm := prior_mass_cut M (a := r s) ⟨hr.le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  exact (norm_setIntegral_le_of_norm_le_const (f := f) (C := B) (measure_lt_top _ _)
    (fun x _ => hb x)).trans_eq (by rw [hm])

/-- The first-order expansion at a strict threshold only needs a Lipschitz bound
on the conditional means of one fixed cut test. No continuity of f is required. -/
theorem hit_center_bound (M : Model d) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hc : ∀ x, |f x| ≤ C) :
    |fluidRecordMean M t (cutTest M (r b) f) - fluidLiveMean M b f -
      fluidLiveMean M b f * (t-b)| ≤ 2*C*(t-b)^2 := by
  let g := cutTest M (r b) f
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf hc (r b)
  have hge : fluidLiveMean M b g = fluidLiveMean M b f := by
    have hgg : cutTest M (r b) g = g := by
      funext x
      by_cases h : M.mass x < r b <;> simp [cutTest,g,h]
    exact (fluidRecordMean_cutTest M b g).symm.trans
      ((congrArg _ hgg).trans (fluidRecordMean_cutTest M b f))
  let F := fun s => fluidLiveMean M s (replacementTest M (r s) g)
  have hi : IntervalIntegrable F volume 0 b := intervalIntegrable_fluidInflow M hb hg bg
  have hj : IntervalIntegrable F volume 0 t := intervalIntegrable_fluidInflow M ht hg bg
  have he : fluidRecordMean M t g - fluidLiveMean M b f - fluidLiveMean M b f * (t-b) =
      ∫ s in b..t, F s - fluidLiveMean M b f := by
    rw [intervalIntegral.integral_sub (hi.symm.trans hj) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left hj hi]
    rw [← fluidRecordMean_cutTest M b f]
    change fluidRecordMean M t g - fluidRecordMean M b g - _ = _
    rw [fluidRecordMean_eq_prior_add_inflow M ht hg bg, fluidRecordMean_eq_prior_add_inflow M hb hg bg]
    dsimp only [F]
    ring
  rw [he, ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*C*|t-b|) ?_).trans_eq
  · rw [mul_assoc, ← sq, sq_abs]
  intro s hs
  rw [Real.norm_eq_abs, show F s = fluidLiveMean M s g from
    fluidLiveMean_replacementTest M s hg bg, ← hge]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc 0)
  rcases le_total b t with h|h
  · rw [uIoc_of_le h] at hs
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (abs_fluidLiveMean_time_sub_le M hb hs.1.le hg bg).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hs.2 le_rfl) (by positivity))
  · rw [uIoc_of_ge h] at hs
    rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h)]
    exact (abs_fluidLiveMean_time_sub_le M (ht.trans hs.1.le) hs.2 hg bg).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hs.1.le) (by positivity))

private theorem r_tangent (x y : ℝ) : 0 ≤ r x - r y + r y * (x-y) := by
  have he : r x = r y * Real.exp (y-x) := by unfold r; rw [← Real.exp_add]; ring_nf
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (show 0 ≤ r y from (Real.exp_pos _).le)]

theorem r_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |r x-r y| ≤ |x-y| := by
  have hl {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : |r s-r t| ≤ |s-t| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (show r t ≤ r s from Real.exp_le_exp.mpr (neg_le_neg hst))),
      abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (show r s-r t ≤ r s*(t-s) by linarith [r_tangent t s]).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hst) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)))
  rcases le_total x y with h|h
  · exact hl hx h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact hl hy h

theorem r_taylor {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |r x - r y + r y * (x-y)| ≤ (x-y)^2 := by
  rw [abs_of_nonneg (r_tangent x y)]
  calc
    _ ≤ (r y-r x)*(x-y) := by linarith [r_tangent y x]
    _ ≤ |(r y-r x)*(x-y)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul,abs_sub_comm (r y),← sq_abs (x-y),sq]
      exact mul_le_mul_of_nonneg_right (r_lipschitz hx hy) (abs_nonneg _)

theorem hitProduct_bounds (n k : ℕ) :
    (1 - 1 / population n)^k ∈ Icc (0:ℝ) 1 := by
  have hN : 1 ≤ population n := by simp [population]; linarith
  have hN' := zero_lt_one.trans_le hN
  have hb := sub_nonneg.mpr ((div_le_one hN').mpr hN)
  exact ⟨pow_nonneg hb _,pow_le_one₀ hb (sub_le_self _ (by positivity))⟩

/-- The geometric and exponential survival weights differ by at most one squared
mesh width per completed event. -/
theorem hitProduct_sub_r (n k : ℕ) :
    |(1-1/population n)^k - r (k/population n)| ≤ (k/population n) / population n := by
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  let u := 1/N
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hdiff : |1-u - r u| ≤ u^2 := by
    rw [abs_sub_comm,show r u - (1-u) = r u - r 0 + r 0 * (u-0) by simp [r]; ring]
    simpa using r_taylor hu le_rfl
  induction k with
  | zero => simp [r]
  | succ k ih =>
    let p := (1-u)^k
    let t := k/N
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have he : (↑(k+1 : ℕ) : ℝ)/N = t+u := by push_cast; rw [add_div]
    have hr : r (t+u) = r t * r u := by simp [r,Real.exp_add,mul_comm]
    have hh : |p| ≤ 1 := by rw [abs_of_nonneg (hitProduct_bounds n k).1]; exact (hitProduct_bounds n k).2
    have hr' : |r u| ≤ 1 := by
      rw [r,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]; exact neg_nonpos.mpr hu
    change |(1-u)^(k+1) - r (↑(k+1 : ℕ)/N)| ≤ (↑(k+1 : ℕ)/N)/N
    rw [pow_succ, he, hr]
    change |p*(1-u)-r t*r u| ≤ _
    rw [show p*(1-u)-r t*r u = p*(1-u-r u)+(p-r t)*r u by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hh).trans hdiff)
      ((mul_le_of_le_one_right (abs_nonneg _) hr').trans ih)).trans_eq ?_
    change u^2 + t/N = _
    dsimp [u]
    ring

end ParticleReview
