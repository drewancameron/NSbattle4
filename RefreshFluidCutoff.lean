module

public import FluidUniqueness
public import RefreshBalance
public import RefreshSchedule

/-! # Fluid cutoff perturbation for ordered refreshment schedules (G3.33) -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- G3.33 for the deterministic fluid measure. Invariance removes the kernel
change from the constant-density part of the prior. The remaining discrepancy
is supported on the strip between the two strict cutoffs. -/
theorem abs_fluidRecordMean_inflow_sub_live_le_of_setIntegral (M : Model d)
    {t q : ℝ} (ht : 0 ≤ t)
    (hq : q ∈ Icc 0 1) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) {P : Point d → ℝ} (hP : Measurable P) (bP : ∀ x, |P x| ≤ C)
    (hstationary : (∫ x in {x | M.mass x < q}, P x ∂M.prior) =
      ∫ x in {x | M.mass x < q}, f x ∂M.prior) :
    |fluidRecordMean M t (cutTest M q P) - fluidLiveMean M t f| ≤
      2 * Real.exp t * C * |q - r t| := by
  let h := Real.exp t
  let w := recordDensity M t
  let S (a : ℝ) := {x | M.mass x < a}
  let strip := S (max q (r t)) \ S (min q (r t))
  let D (x : Point d) := (w x-h)*cutTest M q P x + h*(cutTest M q f x - cutTest M (r t) f x)
  have hh : 0 ≤ h := (Real.exp_pos _).le
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have hr : r t ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hw (x) : w x ∈ Icc 0 h := by
    dsimp [w, recordDensity, h]
    split_ifs with hz
    · exact ⟨le_min hh (inv_nonneg.mpr hz.le), min_le_left ..⟩
    · exact ⟨hh, le_rfl⟩
  have hwflat {x} (hx : M.mass x < r t) : w x = h := by
    have hi : (r t)⁻¹ = h := by simp [r,h,Real.exp_neg]
    by_cases hz : 0 < M.mass x
    · have hle : h ≤ (M.mass x)⁻¹ := hi.symm.trans_le (inv_anti₀ hz hx.le)
      exact (ite_eq_left hz).trans (min_eq_left hle)
    · exact ite_eq_right hz
  have hmS (a : ℝ) : MeasurableSet (S a) := measurableSet_lt M.measurable_mass measurable_const
  have cut_bound (a : ℝ) {g : Point d → ℝ} (bg : ∀ x, |g x| ≤ C) (x) :
      |cutTest M a g x| ≤ C := by by_cases hz : M.mass x < a <;> simp [cutTest,hz,bg,hC]
  have intCut (a : ℝ) {g : Point d → ℝ} (mg : Measurable g) (bg : ∀ x, |g x| ≤ C) :
      Integrable (cutTest M a g) M.prior :=
    .of_bound (mg.indicator (hmS a)).aestronglyMeasurable C (ae_of_all _ (cut_bound a bg))
  have hw' : Measurable w := Measurable.ite (measurableSet_lt measurable_const M.measurable_mass)
    (measurable_const.min M.measurable_mass.inv) measurable_const
  have hwP : Integrable (fun x => w x * cutTest M q P x) M.prior :=
    .of_bound (hw'.mul (hP.indicator (hmS q))).aestronglyMeasurable (h*C)
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x).1]
        exact mul_le_mul (hw x).2 (cut_bound q bP x) (abs_nonneg _) hh)
  have hinv : (∫ x, cutTest M q P x ∂M.prior) = ∫ x, cutTest M q f x ∂M.prior := by
    change (∫ x, (S q).indicator P x ∂M.prior) = ∫ x, (S q).indicator f x ∂M.prior
    rw [integral_indicator (hmS q), integral_indicator (hmS q), hstationary]
  have hInt : (∫ x, D x ∂M.prior) =
      fluidRecordMean M t (cutTest M q P) - fluidLiveMean M t f := by
    have he (x) : D x = (w x * cutTest M q P x - h * cutTest M q P x) +
        h*(cutTest M q f x-cutTest M (r t) f x) := by dsimp [D]; ring
    simp_rw [he]
    have hi₁ : Integrable (fun x => w x * cutTest M q P x - h * cutTest M q P x) M.prior :=
      hwP.sub ((intCut q hP bP).const_mul h)
    have hi₂ : Integrable (fun x => h*(cutTest M q f x - cutTest M (r t) f x)) M.prior :=
      ((intCut q hf hb).sub (intCut (r t) hf hb)).const_mul h
    rw [integral_add hi₁ hi₂,
      integral_sub hwP ((intCut q hP bP).const_mul _), integral_const_mul, integral_const_mul,
      integral_sub (intCut q hf hb) (intCut (r t) hf hb), hinv, fluidLiveMean, div_eq_mul_inv]
    change _ = (∫ x, w x * cutTest M q P x ∂M.prior) - _ * (r t)⁻¹
    rw [show (r t)⁻¹ = h by simp [r,h,Real.exp_neg]]
    ring
  have hsupp : strip.indicator D = D := by
    funext x
    by_cases hx : x ∈ strip
    · exact indicator_of_mem hx D
    rw [indicator_of_notMem hx]
    change ¬ (M.mass x < max q (r t) ∧ ¬M.mass x < min q (r t)) at hx
    by_cases hmin : M.mass x < min q (r t)
    · obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hmin
      simp [D, hwflat h₂, cutTest, h₁,h₂]
    · have hmax : ¬ M.mass x < max q (r t) := fun h => hx ⟨h,hmin⟩
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp (not_lt.mp hmax)
      simp [D,cutTest,not_lt.mpr h₁,not_lt.mpr h₂]
  have bD (x : Point d) : |D x| ≤ 2*h*C := by
    have hwd : |w x-h| ≤ h := abs_le.mpr ⟨by linarith [(hw x).1], by linarith [(hw x).2]⟩
    have hd : |cutTest M q f x - cutTest M (r t) f x| ≤ C := by
      by_cases h₁ : M.mass x < q <;> by_cases h₂ : M.mass x < r t <;> simp [cutTest,h₁,h₂,hb,hC]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hh]
    exact (add_le_add (mul_le_mul hwd (cut_bound q bP x) (abs_nonneg _) hh)
      (mul_le_mul_of_nonneg_left hd hh)).trans_eq (by ring)
  have hmass : M.prior.real strip = |q-r t| := by
    rw [measureReal_sdiff (s₁ := S (max q (r t))) (s₂ := S (min q (r t)))
      (fun x (hx : M.mass x < min q (r t)) => (show M.mass x < max q (r t) from hx.trans_le min_le_max)) (hmS _),
      prior_mass_cut M ⟨hq.1.trans (le_max_left ..), max_le hq.2 hr.2⟩,
      prior_mass_cut M ⟨le_min hq.1 hr.1, (min_le_left ..).trans hq.2⟩, max_sub_min_eq_abs']
  rw [← hInt, ← hsupp, integral_indicator ((hmS _).diff (hmS _))]
  exact (norm_setIntegral_le_of_norm_le_const (f := D) (C := 2*h*C) (measure_lt_top _ _) (fun x _ => bD x)).trans_eq (by rw [hmass])

namespace RefreshSchedule
variable {M : Model d} (S : RefreshSchedule M)

/-- G3.33 with the smaller constant used in the one-step drift estimate.
The moves may be noncommuting and the seed may lie exactly on the boundary. -/
theorem abs_fluidRecordMean_inflow_sub_live_le (hrev : S.Reversible)
    {t q : ℝ} (ht : 0 ≤ t) (hq : q ∈ Icc 0 1) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |fluidRecordMean M t (cutTest M q (refreshProduct M S.moves q f)) - fluidLiveMean M t f| ≤
      2 * Real.exp t * C * |q - r t| :=
  abs_fluidRecordMean_inflow_sub_live_le_of_setIntegral M ht hq hf hb
    (measurable_refreshProduct M S.moves S.markov_moves q hf)
    (abs_refreshProduct_le M S.moves S.markov_moves q hb)
    (setIntegral_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) q hf hb)

/-- The two deterministic record inflows in G3.33, uniformly through H, with
the manuscript constant (1+2T)exp(H). Both kernel evaluations use their own cut. -/
theorem abs_fluidRecordMean_inflow_sub_inflow_le (hrev : S.Reversible) {H t q : ℝ}
    (ht : t ∈ Icc 0 H) (hq : q ∈ Icc 0 1) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |fluidRecordMean M t (cutTest M q (refreshProduct M S.moves q f)) -
      fluidRecordMean M t (cutTest M (r t) (refreshProduct M S.moves (r t) f))| ≤
      (1+2*(M.T:ℝ)) * Real.exp H * C * |q-r t| := by
  rw [fluidRecordMean_cutTest, fluidLiveMean_refreshProduct M S.moves S.markov_moves (S.reversible_moves hrev) t hf hb]
  apply (S.abs_fluidRecordMean_inflow_sub_live_le hrev ht.1 hq hf hb).trans
  have hC := (abs_nonneg _).trans (hb 0)
  have hT : (1:ℝ) ≤ M.T := by exact_mod_cast M.T_pos
  gcongr
  · linarith
  · exact ht.2

end RefreshSchedule
end NestedSampling
