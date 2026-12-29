module

public import ParticleGrowingLocalCut
public import BorelShellDerivative
import all DifferentiableCutResidual
import CenteredClassError

/-! # Two moving endpoints at a fixed trace (G4.48–50)

After subtracting the trace at the observation mass the cumulative prior
integral has derivative zero there. Both the random threshold and the
right endpoint must be compared to that same observation mass. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Subtracting the trace from the mark cancels the first-order motion
of its strict cumulative integral. Only an interior neighborhood is used. -/
theorem shifted_prior_derivative {s : ℝ} (hs : 0 < s) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {c : ℝ}
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) c (r s)) (K : ℝ) :
    HasDerivAt (fun a => ∫ x, cutTest M a (fun y => (f y - c)/K) x ∂M.prior) 0 (r s) := by
  have h := (hd.sub ((hasDerivAt_id' (r s)).mul_const c)).div_const K
  rw [one_mul, sub_self, zero_div] at h
  apply h.congr_of_eventuallyEq
  have hs' : r s ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hs)⟩
  filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with a ha
  have hA := measurableSet_lt M.measurable_mass (measurable_const (a := a))
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
  change (∫ x, {y | M.mass y < a}.indicator (fun y => (f y - c)/K) x ∂M.prior) =
    ((∫ x, {y | M.mass y < a}.indicator f x ∂M.prior) - a*c)/K
  rw [integral_indicator hA, integral_indicator hA, integral_div,
    integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    prior_mass_cut M (Ioo_subset_Icc_self ha)]

namespace Wide

/-- G4.49 for a fixed bounded mark whose cumulative prior integral
has derivative zero at the observation mass.
The localization radius (R+D)/√N covers the two endpoints even when the
scaled width does not tend to zero. A fourth moment of the threshold handles the complement of the local event. -/
theorem priorShift_zero (K : ∀ n, Width n)
    (hw : RootBound K)
    (hrev : S.Reversible) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a g x ∂M.prior) 0 (r s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Noise M (K n) → ℝ, 0 ≤ W ∧ MemLp W 2 (runLaw M (K n)) ∧
      lpNorm W 2 (runLaw M (K n)) < ε ∧ ∀ ω,
        let j := completed (K n) s
        |sqrt (population n) * priorShift M (K n) j (threshold S (K n) ω j) g| ≤ W ω := by
  have hH := (hs.1.trans hs.2).le
  obtain ⟨C,hC,hQ⟩ := fluctuations_bound S hrev 4 (by decide) hH
  have ht : Tendsto (fun R : ℝ => (exp H/R)*(C*C)) atTop (𝓝 0) := by
    simpa using (Tendsto.const_div_atTop (𝕜 := ℝ) tendsto_id (exp H)).mul_const (C*C)
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually_lt_const (half_pos hε))).exists
  obtain ⟨D,hD,hwidth⟩ := hw.scaled_fraction_lt
  let e := (ε/2) / (exp H * (R+D))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ,hδ,hlin⟩ := two_endpoint_error hd he
  have hgap : Tendsto (fun n => (R+D)/sqrt (population n)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop _
  have hhalf := hw.fraction_tendsto.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hhalf,hgap.eventually_lt_const hδ, hwidth] with n hkn hη hp
  obtain ⟨Q,hq,hm,hl,hQ'⟩ := hQ (K n) hkn hg bg
  norm_num only [Nat.cast_ofNat] at hm hl
  obtain ⟨hm',hl'⟩ := lpNorm_mul_four_four_le hm hm
  have hc : 0 ≤ exp H / R := by positivity
  refine ⟨(fun _ => ε/2) + (exp H/R) • (Q*Q),
    fun ω => add_nonneg (half_pos hε).le (mul_nonneg hc (mul_self_nonneg _)),
    (memLp_const _).add (hm'.const_smul _),?_,?_⟩
  · apply lt_of_le_of_lt (lpNorm_add_le (memLp_const _) (by norm_num))
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hc,
      lpNorm_const (by norm_num) (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
      Real.norm_of_nonneg (half_pos hε).le]
    have h := (mul_le_mul_of_nonneg_left (hl'.trans (mul_le_mul hl hl lpNorm_nonneg hC))
      hc).trans_lt hR'
    linarith only [h]
  intro ω j
  let q := threshold S (K n) ω j
  let u := sqrt (population n)
  let b := r (time (K n) (j+1))
  have hu : 0 < u := by unfold u population; positivity
  have hcell : s ∈ Icc (time (K n) j) (time (K n) (j+1)) :=
    ⟨time_completed_le (K n) hs.1.le,(lt_time_completed_succ (K n) s).le⟩
  have hj := hcell.1.trans hs.2.le
  have hq' : u * |q-b| ≤ Q ω := (hQ' ω j hj).2.1
  change |u * priorShift M (K n) j q g| ≤ ε/2 + exp H/R * (Q ω * Q ω)
  rw [abs_mul,abs_of_pos hu]
  by_cases h : Q ω ≤ R
  · apply le_add_of_le_of_nonneg _ (mul_nonneg hc (mul_self_nonneg _))
    have h₁ := (Wide.scaled_cell_gap S (K n) ω hcell hp (hq'.trans h)).le
    have h₂ : |b-r s| ≤ (R+D)/u := by
      refine (cell_cut_gap (K n) j hcell).trans ((le_div_iff₀' hu).mpr ?_)
      exact hp.le.trans (le_add_of_nonneg_left hR.le)
    have hl := hlin h₁ h₂ hη
    rw [mul_zero,sub_zero] at hl
    rw [priorShift,abs_mul,r,exp_neg,inv_inv,abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (exp_le_exp.mpr hj) hl (abs_nonneg _) (exp_pos _).le) hu.le).trans_eq ?_
    change u * (exp H * (e*((R+D)/u))) = ε/2
    unfold e
    field_simp
  · apply le_add_of_nonneg_of_le (half_pos hε).le
    refine (mul_le_mul_of_nonneg_left (abs_priorShift_le M (K n) j q hg bg) hu.le).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul (exp_le_exp.mpr hj) hq' (mul_nonneg hu.le (abs_nonneg _))
      (exp_pos _).le).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_not_ge h) (hq ω))
      (exp_pos _).le

end Wide

/-- G4.49 for a fixed bounded mark whose cumulative prior integral
has derivative zero at the observation mass.
A fourth moment of the threshold handles the complement of the local event. -/
theorem priorShift_zero (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a g x ∂M.prior) 0 (r s))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : Noise M (K n) → ℝ, 0 ≤ W ∧ MemLp W 2 (runLaw M (K n)) ∧
      lpNorm W 2 (runLaw M (K n)) < ε ∧ ∀ ω,
        let j := completed (K n) s
        |sqrt (population n) * priorShift M (K n) j (threshold S (K n) ω j) g| ≤ W ω :=
  Wide.priorShift_zero S K (Wide.RootBound.of_tendsto hw) hrev hs hg bg hd hε

end ParticleReview.Growing
