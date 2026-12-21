module

public import ParticleE2Equation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # E2. Uniform comparison with the all-rejection response

The positive step operator has mass at most one. Iterating the difference
equation traps the error between zero and the explicit barrier, up to a
factorial remainder on both sides. The remainder vanishes at fixed b. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Filter
namespace ParticleReview

variable {d : ℕ} {s b : ℝ}

private theorem step_sub_le {M : Model d} (S : RefreshSchedule M) (v : ℝ)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B L : ℝ} (bf : ∀ y, |f y| ≤ B) (bg : ∀ y, |g y| ≤ B)
    (hL : 0 ≤ L) (h : ∀ y, f y - g y ≤ L) (x : Point d) :
    supportedStep S v f x - supportedStep S v g x ≤ L := by
  obtain ⟨μ,hμ,he⟩ := supportedStep_measure S v x
  have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have hj : Integrable g μ := .of_bound hg.aestronglyMeasurable B (ae_of_all _ bg)
  rw [he f hf B bf,he g hg B bg,← integral_sub hi hj]
  refine (integral_mono (hi.sub hj) (integrable_const L) h).trans ?_
  rw [← he (fun _ => L) measurable_const L (fun _ => (abs_of_nonneg hL).le)]
  exact (le_abs_self _).trans (abs_supportedStep_le S v
    (fun _ => (abs_of_nonneg hL).le) x)

private def barrier (C b v : ℝ) := C * (b-v) * r v

private theorem integral_barrier (C : ℝ) (hsb : s ≤ b) :
    (∫ v in Ioo s b, barrier C b v + C * r v) = barrier C b s := by
  have hc : Continuous (fun v => barrier C b v + C * r v) := by
    unfold barrier r
    fun_prop
  have hd (v : ℝ) : HasDerivAt (fun w => -barrier C b w)
      (barrier C b v + C * r v) v := by
    have h := (((hasDerivAt_id' v).const_sub b).const_mul C).mul (hasDerivAt_id' v).neg.exp
    convert h.neg using 1
    · rfl
    · simp only [Pi.neg_apply,barrier,r]
      ring
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hsb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable s b)]
  simp [barrier]

private def remainder (b : ℝ) (n : ℕ) (v : ℝ) :=
  (2 * Real.exp b) * ((b-v)^n / n.factorial)

private theorem integral_remainder (n : ℕ) (hsb : s ≤ b) :
    (∫ v in Ioo s b, remainder b n v) = remainder b (n+1) s := by
  unfold remainder
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsb,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_left (fun x => x^n), integral_pow]
  simp only [sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem abs_response_le (M : Model d) (hsb : s ≤ b) (x : Point d) :
    |rareResponse M s b x| ≤ Real.exp (b-s) := by
  have h := rareResponse_mem_Icc M hsb x
  rw [abs_of_nonneg h.1]
  exact h.2

private theorem step_bound (M : Model d) {v C : ℝ} (hC : 0 ≤ C)
    (hv : 0 ≤ v) (hvb : v ≤ b)
    (hrem : ∀ x, replacementTest M (r v) (rareResponse M v b) x -
      rareHolding M v x * rareResponse M v b x ∈ Icc 0 (C * r v))
    (n : ℕ)
    (h : ∀ y, rareClock M v b y - rareResponse M v b y ∈
      Icc (-remainder b n v) (barrier C b v + remainder b n v))
    (x : Point d) :
    supportedStep (.gaussian M) v (rareClock M v b) x -
      rareHolding M v x * rareResponse M v b x ∈
        Icc (-remainder b n v) ((barrier C b v + C * r v) + remainder b n v) := by
  have hm := measurable_rareClock M hv hvb
  have hg := measurable_rareResponse M v b
  have bf := abs_rareClock_le M hv hvb
  have bg := abs_response_le M hvb
  have hp : 0 ≤ remainder b n v := by
    have := sub_nonneg.mpr hvb
    unfold remainder
    positivity
  have hq : 0 ≤ barrier C b v :=
    mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hvb)) (Real.exp_pos _).le
  have h₁ := step_sub_le (.gaussian M) v hg hm bg bf hp
    (fun y => by linarith only [(h y).1]) x
  have h₂ := step_sub_le (.gaussian M) v hm hg bf bg (add_nonneg hq hp)
    (fun y => (h y).2) x
  have hj : supportedStep (.gaussian M) v (rareResponse M v b) x -
      rareHolding M v x * rareResponse M v b x ∈ Icc 0 (C * r v) := by
    rw [supportedStep,RefreshSchedule.gaussian_moves,
      refreshProduct_gaussian_eq_replacementTest M _ _ hg bg,cutTest]
    split
    · exact hrem x
    · rename_i hx
      have hz : ¬ M.mass x < r b := not_lt.mpr
        ((Real.exp_le_exp.mpr (neg_le_neg hvb)).trans (le_of_not_gt hx))
      have hpv : 0 ≤ C * r v := mul_nonneg hC (Real.exp_pos _).le
      simp [rareResponse,cutTest,hz,hpv]
  exact ⟨by linarith only [h₁,hj.1],by linarith only [h₂,hj.2]⟩

private theorem iterative_bound (M : Model d) {C : ℝ} (hC : 0 ≤ C)
    (hrem : ∀ v : ℝ, 0 ≤ v → v ≤ b → ∀ x, replacementTest M (r v) (rareResponse M v b) x -
      rareHolding M v x * rareResponse M v b x ∈ Icc 0 (C * r v))
    (n : ℕ) (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    rareClock M s b x - rareResponse M s b x ∈
      Icc (-remainder b n s) (barrier C b s + remainder b n s) := by
  induction n generalizing s x with
  | zero =>
    have hp : 0 ≤ barrier C b s :=
      mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hsb)) (Real.exp_pos _).le
    have he := Real.exp_le_exp.mpr (sub_le_self b hs)
    obtain ⟨h₁,h₂⟩ := abs_le.mp (abs_rareClock_le M hs hsb x)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (abs_response_le M hsb x)
    simp only [remainder,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,mem_Icc]
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨hi,hf⟩ := rareClock_eq_first M hs hsb x
    obtain ⟨hj,hg⟩ := rareResponse_eq_first M hsb x
    rw [hf,hg,add_sub_add_left_eq_sub,← integral_sub hi hj]
    have h (v : ℝ) (hv : v ∈ Ioo s b) :=
      step_bound M hC (hs.trans hv.1.le) hv.2.le
        (hrem v (hs.trans hv.1.le) hv.2.le) n (ih (hs.trans hv.1.le) hv.2.le) x
    have hr : IntegrableOn (remainder b n) (Ioo s b) :=
      (show Continuous (remainder b n) by unfold remainder; fun_prop).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hb : IntegrableOn (fun v => barrier C b v + C * r v) (Ioo s b) :=
      (show Continuous (fun v => barrier C b v + C * r v) by unfold barrier r; fun_prop
        ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    constructor
    · rw [← integral_remainder n hsb,← integral_neg]
      exact setIntegral_mono_on hr.neg (hi.sub hj) measurableSet_Ioo fun v hv => (h v hv).1
    · rw [← integral_remainder n hsb,← integral_barrier C hsb,← integral_add hb hr]
      exact setIntegral_mono_on (hi.sub hj) (hb.add hr) measurableSet_Ioo fun v hv => (h v hv).2

/-- The holding paths give a lower bound. The error from at least one accepted
proposal is controlled uniformly over all starting points and lower times. -/
theorem rareComparison (M : Model d) (C : ℝ) (hC : 0 ≤ C)
    (hrem : ∀ b : ℝ, 1 ≤ b → ∀ s : ℝ, 0 ≤ s → s ≤ b → ∀ f : Point d → ℝ,
      Measurable f → (∀ y, f y ∈ Icc 0 (Real.exp (b-s))) → (∀ y, r b ≤ M.mass y → f y = 0) →
      ∀ x, replacementTest M (r s) f x - rareHolding M s x * f x ∈ Icc 0 (C * r s))
    {b s : ℝ} (hb : 1 ≤ b) (hs : 0 ≤ s) (hsb : s ≤ b) (x : Point d) :
    rareClock M s b x - rareResponse M s b x ∈ Icc 0 (C * (b-s) * r s) := by
  have hj (v : ℝ) (hv : 0 ≤ v) (hvb : v ≤ b) :=
    hrem b hb v hv hvb _ (measurable_rareResponse M v b) (rareResponse_mem_Icc M hvb)
      (fun y hy => by simp [rareResponse,cutTest,hy.not_gt])
  have h (n : ℕ) := iterative_bound M hC hj n hs hsb x
  have ht : Tendsto (fun n => remainder b n s) atTop (nhds 0) := by
    simpa only [mul_zero,remainder] using
      (Real.summable_pow_div_factorial (b-s)).tendsto_atTop_zero.const_mul (2 * Real.exp b)
  constructor
  · have hl := le_of_tendsto ht.neg (Eventually.of_forall fun n => (h n).1)
    simpa only [neg_zero] using hl
  · have hu := ge_of_tendsto (ht.const_add (barrier C b s)) (Eventually.of_forall fun n => (h n).2)
    simpa only [add_zero,barrier] using hu

end ParticleReview
