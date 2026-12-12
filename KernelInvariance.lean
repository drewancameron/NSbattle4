module

public import MetropolisBirth
public import PriorMass
public import ProposalSymmetry
import Mathlib.MeasureTheory.Group.Prod

/-! # Balance of a constrained Metropolis attempt under the prior -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace NestedSampling
variable {d : ℕ}

/-- Acceptance probability from physical position x to proposal y at mass cutoff a. -/
def massAcceptance (M : Model d) (a : ℝ) (x y : Point d) : ℝ :=
  if M.mass y < a then min 1 (M.p y / M.p x) else 0

theorem massAcceptance_mem_Icc (M : Model d) (a : ℝ) (x y : Point d) :
    massAcceptance M a x y ∈ Icc 0 1 := by
  unfold massAcceptance
  split_ifs
  · exact ⟨le_min zero_le_one (div_nonneg (M.p_pos y).le (M.p_pos x).le), min_le_left ..⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem measurable_massAcceptance {Ω : Type*} [MeasurableSpace Ω] (M : Model d) (a : ℝ)
    {x y : Ω → Point d} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => massAcceptance M a (x z) (y z)) :=
  Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
    (measurable_const.min ((M.p_smooth.continuous.measurable.comp hy).div (M.p_smooth.continuous.measurable.comp hx)))
    measurable_const

/-- For both endpoints inside the cut, the accepted mass density is the smaller of
the two prior densities. Outside the cut it vanishes. -/
theorem priorDensity_mul_cut_acceptance (M : Model d) (a : ℝ) (x y : Point d) :
    M.p x * (if M.mass x < a then massAcceptance M a x y else 0) =
      if M.mass x < a ∧ M.mass y < a then min (M.p x) (M.p y) else 0 := by
  by_cases hx : M.mass x < a <;> by_cases hy : M.mass y < a <;>
    simp [hx, hy, massAcceptance, mul_min_of_nonneg _ _ (M.p_pos x).le,
      mul_div_cancel₀ (M.p y) (M.p_pos x).ne']

/-- Reversing an accepted position and its increment preserves the proposal reference measure. -/
theorem measurePreserving_proposal_reversal (M : Model d) :
    MeasurePreserving (fun z : Point d × Point d => (z.1 + z.2, -z.2))
      (volume.prod M.proposal) (volume.prod M.proposal) :=
  ((MeasurePreserving.id volume).prod M.toSamplerData.measurePreserving_neg_proposal).comp (measurePreserving_add_prod volume M.proposal)

private theorem prior_prod_integral (M : Model d) (g : Point d × Point d → ℝ) :
    ∫ z, g z ∂M.prior.prod M.proposal = ∫ z, M.p z.1 * g z ∂volume.prod M.proposal := by
  change ∫ z, g z ∂(volume.withDensity (fun x => ENNReal.ofReal (M.p x))).prod M.proposal = _
  have hp := M.p_smooth.continuous.measurable.ennreal_ofReal
  have hp' : Measurable (fun z : Point d × Point d => ENNReal.ofReal (M.p z.1)) := hp.comp measurable_fst
  rw [prod_withDensity_left hp, integral_withDensity_eq_integral_toReal_smul hp'
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (M.p_pos _).le, smul_eq_mul]

/-- Detailed balance of the accepted part for any test of the ordered endpoint pair. -/
theorem integral_accepted_swap (M : Model d)
    (a : ℝ) (g : Point d → Point d → ℝ) :
    (∫ z : Point d × Point d,
      (if M.mass z.1 < a then massAcceptance M a z.1 (z.1 + z.2) else 0) * g z.1 (z.1 + z.2)
        ∂M.prior.prod M.proposal) =
    ∫ z : Point d × Point d,
      (if M.mass z.1 < a then massAcceptance M a z.1 (z.1 + z.2) else 0) * g (z.1 + z.2) z.1
        ∂M.prior.prod M.proposal := by
  let reverse := fun z : Point d × Point d => (z.1 + z.2, -z.2)
  have hinv : Function.Involutive reverse := by intro z; simp [reverse]
  have hrev := measurePreserving_proposal_reversal M
  let T := MeasurableEquiv.ofInvolutive reverse hinv hrev.measurable
  let F := fun z : Point d × Point d =>
    (if M.mass z.1 < a ∧ M.mass (z.1 + z.2) < a then min (M.p z.1) (M.p (z.1 + z.2)) else 0) *
      g (z.1 + z.2) z.1
  have hintegral := hrev.integral_comp T.measurableEmbedding F
  simp only [prior_prod_integral, ← mul_assoc, priorDensity_mul_cut_acceptance]
  convert hintegral using 1
  congr 1
  funext z
  simp [F, and_comm, min_comm]

def attemptPayoff (M : Model d) (a : ℝ) (f : Point d → ℝ) (z : Point d × Point d) : ℝ :=
  massAcceptance M a z.1 (z.1 + z.2) * f (z.1 + z.2) +
    (1 - massAcceptance M a z.1 (z.1 + z.2)) * f z.1

theorem attemptTest_eq_integral (M : Model d) (a : ℝ) (f : Point d → ℝ) (x : Point d) :
    attemptTest M a f x = ∫ e, attemptPayoff M a f (x, e) ∂M.proposal := by
  simp [attemptTest, attemptPayoff, massAcceptance, M.p_pos]

theorem measurable_attemptPayoff (M : Model d) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (attemptPayoff M a f) := by
  have hy := (measurable_fst.add measurable_snd : Measurable (fun z : Point d × Point d => z.1 + z.2))
  have hα := measurable_massAcceptance M a measurable_fst hy
  exact (hα.mul (hf.comp hy)).add ((measurable_const.sub hα).mul (hf.comp measurable_fst))

theorem abs_attemptPayoff_le (M : Model d) (a : ℝ) {f : Point d → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (z : Point d × Point d) : |attemptPayoff M a f z| ≤ C := by
  let α := massAcceptance M a z.1 (z.1 + z.2)
  have hα : α ∈ Icc 0 1 := massAcceptance_mem_Icc ..
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)]
  calc
    _ ≤ α * C + (1 - α) * C := add_le_add (mul_le_mul_of_nonneg_left (hb _) hα.1)
      (mul_le_mul_of_nonneg_left (hb _) (sub_nonneg.mpr hα.2))
    _ = C := by ring

theorem measurable_attemptTest (M : Model d) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (attemptTest M a f) := by
  simpa only [funext (attemptTest_eq_integral M a f)] using
    ((measurable_attemptPayoff M a hf).stronglyMeasurable.integral_prod_right' (ν := M.proposal)).measurable

theorem abs_attemptTest_le (M : Model d) (a : ℝ) {f : Point d → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) (x : Point d) : |attemptTest M a f x| ≤ C := by
  rw [attemptTest_eq_integral, ← Real.norm_eq_abs]
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := M.proposal) (f := fun e => attemptPayoff M a f (x, e)) (ae_of_all _ fun e => abs_attemptPayoff_le M a hb (x, e))

private def cutPairPayoff (M : Model d) (a : ℝ) (g f : Point d → ℝ)
    (z : Point d × Point d) : ℝ :=
  if M.mass z.1 < a then g z.1 * attemptPayoff M a f z else 0

private theorem integrable_cutPairPayoff (M : Model d) (a : ℝ) {g f : Point d → ℝ}
    (hg : Measurable g) (hf : Measurable f) {B C : ℝ} (hB : ∀ x, |g x| ≤ B) (hC : ∀ x, |f x| ≤ C) :
    Integrable (cutPairPayoff M a g f) (M.prior.prod M.proposal) := by
  have hmeas : Measurable (cutPairPayoff M a g f) := Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp measurable_fst) measurable_const)
    ((hg.comp measurable_fst).mul (measurable_attemptPayoff M a hf)) measurable_const
  apply Integrable.of_bound hmeas.aestronglyMeasurable (B*C) (ae_of_all _ fun z => ?_)
  have hB0 := (abs_nonneg _).trans (hB z.1)
  by_cases hx : M.mass z.1 < a
  · simp only [cutPairPayoff, hx, ite_true, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB _) (abs_attemptPayoff_le M a hC _) (abs_nonneg _) hB0
  · simp [cutPairPayoff, hx, mul_nonneg hB0 ((abs_nonneg _).trans (hC z.1))]

private theorem integral_cutPairPayoff (M : Model d) (a : ℝ) (g f : Point d → ℝ)
    (hint : Integrable (cutPairPayoff M a g f) (M.prior.prod M.proposal)) :
    ∫ z, cutPairPayoff M a g f z ∂M.prior.prod M.proposal =
      ∫ x in {x | M.mass x < a}, g x * attemptTest M a f x ∂M.prior := by
  rw [integral_prod _ hint, ← integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : M.mass x < a
  · simp [cutPairPayoff, hx, Set.indicator, attemptTest_eq_integral, integral_const_mul]
  · simp [cutPairPayoff, hx, Set.indicator]

/-- Detailed balance for one complete attempt, including the rejection value at x.
The prior is restricted to the strict sublevel at both endpoints. -/
theorem integral_mul_attemptTest_swap (M : Model d) (a : ℝ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ} (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    (∫ x in {x | M.mass x < a}, g x * attemptTest M a f x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x * attemptTest M a g x ∂M.prior := by
  have hgf := integrable_cutPairPayoff M a hg hf hC hB
  have hfg := integrable_cutPairPayoff M a hf hg hB hC
  let G := fun x y => g x * f y - f x * g y
  let D := fun z => cutPairPayoff M a g f z - cutPairPayoff M a f g z
  have hD (z : Point d × Point d) : D z =
      (if M.mass z.1 < a then massAcceptance M a z.1 (z.1 + z.2) else 0) * G z.1 (z.1 + z.2) := by
    by_cases hx : M.mass z.1 < a
    · simp [D, G, cutPairPayoff, hx, attemptPayoff]
      ring
    · simp [D, G, cutPairPayoff, hx]
  have hneg : (∫ z, D z ∂M.prior.prod M.proposal) = - ∫ z, D z ∂M.prior.prod M.proposal := by
    calc
      _ = _ := integral_congr_ae (ae_of_all _ hD)
      _ = _ := integral_accepted_swap M a G
      _ = _ := by
        rw [← integral_neg]
        apply integral_congr_ae (ae_of_all _ fun z => ?_)
        rw [hD]
        dsimp [G]
        ring
  rw [← integral_cutPairPayoff M a g f hgf, ← integral_cutPairPayoff M a f g hfg]
  dsimp [D] at hneg
  rw [integral_sub hgf hfg] at hneg
  linarith

@[simp] theorem attemptTest_one (M : Model d) (a : ℝ) (x : Point d) :
    attemptTest M a (fun _ => 1) x = 1 := by
  simp [attemptTest_eq_integral, attemptPayoff]

/-- The restricted prior is invariant under one constrained Metropolis attempt. -/
theorem integral_attemptTest_restrict (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x in {x | M.mass x < a}, attemptTest M a f x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x ∂M.prior := by
  simpa using integral_mul_attemptTest_swap M a hf (g := fun _ => (1 : ℝ)) measurable_const hb
    (fun _ => le_of_eq (abs_one : |(1 : ℝ)| = 1))

/-- Invariance for every finite number of attempts. -/
theorem integral_iterate_attemptTest_restrict (M : Model d) (a : ℝ) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x in {x | M.mass x < a}, ((attemptTest M a)^[k] f) x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x ∂M.prior := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (measurable_attemptTest M a hf) (abs_attemptTest_le M a hb)]
    exact integral_attemptTest_restrict M a hf hb

/-- The T-attempt replacement preserves the prior restricted to every strict mass cutoff. -/
theorem integral_replacementTest_restrict (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ x in {x | M.mass x < a}, replacementTest M a f x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x ∂M.prior :=
  integral_iterate_attemptTest_restrict M a M.T hf hb

theorem measurable_iterate_attemptTest (M : Model d) (a : ℝ) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) : Measurable ((attemptTest M a)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => simpa only [Function.iterate_succ_apply'] using measurable_attemptTest M a ih

theorem abs_iterate_attemptTest_le (M : Model d) (a : ℝ) (k : ℕ) {f : Point d → ℝ}
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : Point d) : |((attemptTest M a)^[k] f) x| ≤ C := by
  induction k generalizing x with
  | zero => exact hb x
  | succ k ih => simpa only [Function.iterate_succ_apply'] using abs_attemptTest_le M a ih x

/-- Reversibility persists for every deterministic number of attempts under the same cutoff. -/
theorem integral_mul_iterate_attemptTest_swap (M : Model d) (a : ℝ) (k : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ} (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    (∫ x in {x | M.mass x < a}, g x * ((attemptTest M a)^[k] f) x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x * ((attemptTest M a)^[k] g) x ∂M.prior := by
  induction k generalizing g with
  | zero => simp [mul_comm]
  | succ k ih =>
    calc
      _ = ∫ x in {x | M.mass x < a}, ((attemptTest M a)^[k] f) x * attemptTest M a g x ∂M.prior := by
        simpa only [Function.iterate_succ_apply'] using integral_mul_attemptTest_swap M a
          (measurable_iterate_attemptTest M a k hf) hg (abs_iterate_attemptTest_le M a k hB) hC
      _ = ∫ x in {x | M.mass x < a}, attemptTest M a g x * ((attemptTest M a)^[k] f) x ∂M.prior := by
        simp only [mul_comm]
      _ = _ := by
        simpa only [Function.iterate_succ_apply] using ih (measurable_attemptTest M a hg) (abs_attemptTest_le M a hC)

/-- Bilinear detailed balance for the physical fixed-length replacement operator. -/
theorem integral_mul_replacementTest_swap (M : Model d) (a : ℝ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ} (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    (∫ x in {x | M.mass x < a}, g x * replacementTest M a f x ∂M.prior) =
      ∫ x in {x | M.mass x < a}, f x * replacementTest M a g x ∂M.prior :=
  integral_mul_iterate_attemptTest_swap M a M.T hf hg hB hC

end NestedSampling
