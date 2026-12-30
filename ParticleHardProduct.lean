module

public import ParticleHardScreen
public import ParticleGateBalance
public import ParticleConullKernel

/-! # Strict physical walks with an averaged filter error

At a given seed, integrate the disagreement probability of two coin
decisions over their common base proposal. A bound e on this integral
at each attempt and seed gives 1−(1−e)^T for terminal rewards in
[0,1]. A failed rank test retains the current state. The cut is arbitrary
and common to the two walks. No continuity of the filters is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Gate

/-- The base attempts may differ with the position in the schedule.
One vector controls the acceptance probabilities for the entire walk. -/
def Screen.attempts {n : ℕ} (G : Screen E r) (R : Fin n → Kernel E E)
    (hR : ∀ j, IsMarkovKernel (R j)) (p : Fin r → Mix.Weight) (j : Fin n) : Kernel E E :=
  @kernel _ _ (R j) (hR j) (G.prob p) (G.section_measurable p)

end Gate

namespace Hard
open Gate

private theorem coin_le {p q u v w z b e : ℝ}
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : w ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (huv : u - v ≤ b) (hwz : w - z ≤ b) (hb : b ≤ 1) (he : |p-q| ≤ e) :
    (p * (u-w) + w) - (q * (v-z) + z) ≤ b + (1-b)*e := by
  rcases le_total p q with h | h
  · have h₁ := mul_le_mul_of_nonneg_left huv hp.1
    have h₂ := mul_le_mul_of_nonneg_left hwz (sub_nonneg.mpr hq.2)
    have h₃ := mul_le_mul_of_nonneg_left (show w - v ≤ 1 by linarith [hw.2,hv.1])
      (sub_nonneg.mpr h)
    have h₄ := mul_le_mul_of_nonneg_left (show q-p ≤ e by linarith [(abs_le.mp he).1])
      (sub_nonneg.mpr hb)
    linarith only [h₁,h₂,h₃,h₄]
  · have h₁ := mul_le_mul_of_nonneg_left huv hq.1
    have h₂ := mul_le_mul_of_nonneg_left hwz (sub_nonneg.mpr hp.2)
    have h₃ := mul_le_mul_of_nonneg_left (show u - z ≤ 1 by linarith [hu.2,hz.1])
      (sub_nonneg.mpr h)
    have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp he).2 (sub_nonneg.mpr hb)
    linarith only [h₁,h₂,h₃,h₄]

variable {S : RefreshSchedule M} (P : Conull.Presentation S E)
    (G : Screen E r) (a : ℝ)

private def reward (f : E → ℝ) (x y : E) : ℝ :=
  if P.rank y < a then f y else f x

private theorem reward_mem {f : E → ℝ} (bf : ∀ y, f y ∈ Icc (0:ℝ) 1) (x y : E) :
    reward P a f x y ∈ Icc (0:ℝ) 1 := by
  unfold reward
  split <;> exact bf _

private theorem reward_measurable {f : E → ℝ} (hf : Measurable f) (x : E) :
    Measurable (reward P a f x) :=
  Measurable.ite (measurableSet_lt P.measurable_rank measurable_const) hf measurable_const

private def average (p : Fin r → Mix.Weight) (f : E → ℝ) (x y : E) : ℝ :=
  (G.prob p x y : ℝ) * (reward P a f x y - f x) + f x

private theorem average_integrable (K : Kernel E E) [IsMarkovKernel K] (p : Fin r → Mix.Weight)
    {f : E → ℝ} (hf : Measurable f) (bf : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : E) :
    Integrable (average P G a p f x) (K x) := by
  have hm : Measurable (fun y => (G.prob p x y : ℝ)) :=
    measurable_subtype_coe.comp (G.section_measurable p).of_uncurry_left
  refine .of_bound ((hm.mul ((reward_measurable P a hf x).sub measurable_const)).add
    measurable_const).aestronglyMeasurable 2 (ae_of_all _ fun y => ?_)
  have hd : |reward P a f x y - f x| ≤ 1 := by
    have h := reward_mem P a bf x y
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,(bf x).1,(bf x).2]
  rw [Real.norm_eq_abs,average]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (G.prob p x y).2.1,abs_of_nonneg (bf x).1]
  linarith only [mul_le_of_le_one_right (G.prob p x y).2.1 hd,(G.prob p x y).2.2,(bf x).2]

private theorem step_eq (K : Kernel E E) [IsMarkovKernel K] (p : Fin r → Mix.Weight)
    {f : E → ℝ} (hf : Measurable f) (bf : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : E) :
    P.targetStep (kernel K (G.prob p) (G.section_measurable p)) a f x =
      ∫ y, average P G a p f x y ∂K x := by
  let g := reward P a f x
  have hg : Measurable g := reward_measurable P a hf x
  have h := measurable_trial _ (G.section_measurable p) x
  have hi : Integrable (fun w : ℝ × E => g (if w.1 < (G.prob p x w.2 : ℝ) then w.2 else x))
      (unitDraw.prod (K x)) := by
    refine .of_bound (hg.comp h).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (reward_mem P a bf x _).1]
    exact (reward_mem P a bf x _).2
  change ∫ y, g y ∂kernel K (G.prob p) (G.section_measurable p) x = _
  rw [kernel_apply,integral_map h.aemeasurable hg.aestronglyMeasurable,integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he : (fun u : ℝ => g (if u < (G.prob p x y : ℝ) then y else x)) =
      fun u => (Iio (G.prob p x y : ℝ)).indicator (fun _ => g y - f x) u + f x := by
    funext u
    by_cases hu : u < (G.prob p x y : ℝ)
    · simp [hu]
    · simp [hu,show g x = f x by simp [g,reward]]
  change ∫ u, g (if u < (G.prob p x y : ℝ) then y else x) ∂unitDraw = _
  rw [he,integral_add ((integrable_const _).indicator measurableSet_Iio) (integrable_const _),
    integral_indicator_const _ measurableSet_Iio,integral_const,measureReal_def,
    Mix.coin_true, ENNReal.toReal_ofReal (G.prob p x y).2.1,probReal_univ,one_smul,smul_eq_mul]
  rfl

private theorem diff_le_one (p q : Fin r → Mix.Weight) (x y : E) :
    |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [(G.prob p x y).2.1,(G.prob p x y).2.2,
    (G.prob q x y).2.1,(G.prob q x y).2.2]

private theorem step_diff (K : Kernel E E) [IsMarkovKernel K] (p q : Fin r → Mix.Weight)
    {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ y, f y ∈ Icc (0:ℝ) 1) (bg : ∀ y, g y ∈ Icc (0:ℝ) 1)
    {b e : ℝ} (hb : b ≤ 1) (hd : ∀ y, |f y - g y| ≤ b)
    (he : ∀ x, (∫ y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ∂K x) ≤ e) (x : E) :
    |P.targetStep (kernel K (G.prob p) (G.section_measurable p)) a f x -
      P.targetStep (kernel K (G.prob q) (G.section_measurable q)) a g x| ≤ b + (1-b)*e := by
  rw [step_eq P G a K p hf bf,step_eq P G a K q hg bg,
    ← integral_sub (average_integrable P G a K p hf bf x)
      (average_integrable P G a K q hg bg x),← Real.norm_eq_abs]
  have hm (w : Fin r → Mix.Weight) : Measurable fun y => (G.prob w x y : ℝ) :=
    measurable_subtype_coe.comp (G.section_measurable w).of_uncurry_left
  have hi : Integrable (fun y => |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)|) (K x) := by
    refine .of_bound (continuous_abs.measurable.comp
      ((hm p).sub (hm q))).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs,abs_abs]
    exact diff_le_one G p q x y
  refine (norm_integral_le_of_norm_le ((integrable_const b).add (hi.const_mul (1-b))) ?_).trans ?_
  · refine ae_of_all _ fun y => ?_
    have hy : |reward P a f x y - reward P a g x y| ≤ b := by
      unfold reward
      split <;> exact hd _
    rw [Real.norm_eq_abs,abs_le']
    refine ⟨coin_le (G.prob p x y).2 (G.prob q x y).2 (reward_mem P a bf x y)
      (reward_mem P a bg x y) (bf x) (bg x) (abs_le.mp hy).2 (abs_le.mp (hd x)).2 hb le_rfl,?_⟩
    rw [neg_sub]
    rw [abs_sub_comm] at hy
    exact coin_le (G.prob q x y).2 (G.prob p x y).2 (reward_mem P a bg x y)
      (reward_mem P a bf x y) (bg x) (bf x) (abs_le.mp hy).2
      (by rw [← neg_sub]; exact (abs_le'.mp (hd x)).2) hb (abs_sub_comm _ _).le
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (he x) (sub_nonneg.mpr hb)) _

private theorem step_mem (K : Kernel E E) [IsMarkovKernel K]
    {f : E → ℝ} (bf : ∀ y, f y ∈ Icc (0:ℝ) 1) (x : E) :
    P.targetStep K a f x ∈ Icc (0:ℝ) 1 := by
  change (∫ y, reward P a f x y ∂K x) ∈ Icc (0:ℝ) 1
  refine ⟨integral_nonneg (fun y => (reward_mem P a bf x y).1),?_⟩
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1)
    (ae_of_all _ fun y => ?_)).trans_eq (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs,abs_of_nonneg (reward_mem P a bf x y).1]
  exact (reward_mem P a bf x y).2

variable (R : Fin M.T → Kernel E E) (hR : ∀ j, IsMarkovKernel (R j))

/-- A bound on proposal-averaged disagreement at each seed and attempt
controls the entire ordered product, uniformly over all common cuts. -/
theorem targetProduct_bound (p q : Fin r → Mix.Weight) {e : ℝ} (he : e ≤ 1)
    (hpq : ∀ j x, (∫ y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ∂R j x) ≤ e)
    {u : E → ℝ} (hu : Measurable u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (x : E) :
    |P.targetProduct (G.attempts R hR p) a u x -
      P.targetProduct (G.attempts R hR q) a u x| ≤ 1 - (1-e)^M.T := by
  let F (w : Fin r → Mix.Weight) (l : List (Fin M.T)) :=
    l.foldr (fun j v => P.targetStep (G.attempts R hR w j) a v) u
  have good (w : Fin r → Mix.Weight) (l : List (Fin M.T)) :
      Measurable (F w l) ∧ ∀ y, F w l y ∈ Icc (0:ℝ) 1 := by
    induction l with
    | nil => exact ⟨hu,bu⟩
    | cons j l ih =>
      let := hR j
      have : IsMarkovKernel (G.attempts R hR w j) := markov _ _ _
      refine ⟨?_,step_mem P a _ ih.2⟩
      exact (P.measurable_targetStep_param (G.attempts R hR w j)
        (a := fun _ : Unit => a) measurable_const
        (f := fun _ => F w l) (ih.1.comp measurable_snd)).comp
          ((measurable_const (a := ())).prodMk measurable_id)
  have hd (l : List (Fin M.T)) : ∀ y, |F p l y - F q l y| ≤ 1 - (1-e)^l.length := by
    induction l with
    | nil => simp [F]
    | cons j l ih =>
      intro y
      let := hR j
      have hb : 1 - (1-e)^l.length ≤ 1 :=
        sub_le_self _ (pow_nonneg (sub_nonneg.mpr he) _)
      have h := step_diff P G a (R j) p q (good p l).1 (good q l).1
        (good p l).2 (good q l).2 hb ih (hpq j) y
      refine h.trans_eq ?_
      rw [List.length_cons,pow_succ]
      ring
  have hm := hd (List.finRange M.T) x
  rw [List.length_finRange] at hm
  exact hm

/-- The linear bound also applies to an error bound greater than one. -/
theorem targetProduct_linear (p q : Fin r → Mix.Weight) {e : ℝ}
    (hpq : ∀ j x, (∫ y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ∂R j x) ≤ e)
    {u : E → ℝ} (hu : Measurable u) (bu : ∀ x, u x ∈ Icc (0:ℝ) 1) (x : E) :
    |P.targetProduct (G.attempts R hR p) a u x -
      P.targetProduct (G.attempts R hR q) a u x| ≤ M.T * e := by
  have he : min 1 e ≤ 1 := min_le_left _ _
  have hm (j x) : (∫ y, |(G.prob p x y : ℝ) - (G.prob q x y : ℝ)| ∂R j x) ≤ min 1 e := by
    let := hR j
    refine le_min ?_ (hpq j x)
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1)
      (ae_of_all _ fun y => ?_)).trans_eq (by rw [probReal_univ,mul_one])
    rw [Real.norm_eq_abs,abs_abs]
    exact diff_le_one G p q x y
  refine (targetProduct_bound P G a R hR p q he hm hu bu x).trans ?_
  have h := one_add_mul_le_pow (a := -min 1 e) (by linarith only [he]) M.T
  rw [← sub_eq_add_neg] at h
  linarith only [h,mul_le_mul_of_nonneg_left (min_le_right 1 e)
    (Nat.cast_nonneg M.T : (0:ℝ) ≤ M.T)]

end Hard
end ParticleReview
