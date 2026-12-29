module

public import ParticleTimeTravelMotionDefs
public import ParticleTimeTravelMotionFresh
import CopyMultiplicity
import RefreshGaussianRows

/-! # A visit estimate from a bounded test chosen at the epoch start

Only the possible survivor labels need small initial test values. The
first victim has no opportunity to pass its weight to a child.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (n j : ℕ)
    (f : Noise M.toSamplerData n → Point d → ℝ) {q c : ℝ}

private def motionRecord (q : ℝ) (k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  population n * q + ∑ i ∈ Finset.range k, f ω (birth M.toSamplerData n ω (j+i+1))

private theorem motion_survivors (hq : 0 ≤ q) (ω : Noise M.toSamplerData n)
    (hp : ∀ x, 0 ≤ f ω x)
    (hr : ∀ (o : OrderCode n) (a : Fin (n+1)),
      let X := live M.toSamplerData n ω j
      f ω (X ((victim M.toSamplerData X o).succAbove a)) ≤ q) (k : ℕ) (o : OrderCode n) :
    let X := live M.toSamplerData n ω (j+k)
    (∑ a : Fin (n+1), f ω (X ((victim M.toSamplerData X o).succAbove a))) ≤
      motionRecord M n j f q k ω := by
  induction k generalizing o with
  | zero =>
    refine (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hr o a)).trans ?_
    simp [motionRecord,population]
    linarith only [hq]
  | succ k ih =>
    let X := live M.toSamplerData n ω (j+k)
    let e := ω.2 (j+k)
    let v := victim M.toSamplerData X e.1
    let Y := live M.toSamplerData n ω (j+k+1)
    change (∑ a : Fin (n+1), f ω (Y ((victim M.toSamplerData Y o).succAbove a))) ≤ _
    have hu : Y = Function.update X v (birth M.toSamplerData n ω (j+k+1)) := by
      unfold Y
      rw [live]
      rfl
    refine le_trans (b := ∑ b, f ω (Y b)) ?_ ?_
    · rw [Fin.sum_univ_succAbove _ (victim M.toSamplerData Y o)]
      exact le_add_of_nonneg_left (hp _)
    rw [Fin.sum_univ_succAbove _ v,hu,Function.update_self]
    simp only [Function.update_of_ne (Fin.succAbove_ne _ _)]
    rw [motionRecord,Finset.sum_range_succ,← add_assoc,add_comm]
    exact add_le_add (ih e.1) le_rfl

variable (hf : Measurable[(completedFiltration M.toSamplerData n j).prod inferInstance]
      (fun p : Noise M.toSamplerData n × Point d => f p.1 p.2))
    (hb : ∀ ω x, f ω x ∈ Icc (0:ℝ) 1)

include hf hb in
private theorem motion_payoff_integrable (k : ℕ) :
    Integrable (fun ω => f ω (birth M.toSamplerData n ω (j+k+1))) (runLaw M.toSamplerData n) := by
  have hm := measurable_id.mono le_rfl ((completedFiltration M.toSamplerData n).le j)
  refine Integrable.of_bound (hf.comp (hm.prodMk (measurable_birth M.toSamplerData n _))).aestronglyMeasurable
    1 (ae_of_all _ fun ω => ?_)
  change ‖f ω _‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1]
  exact (hb _ _).2

include hf hb in
private theorem motion_record_integrable (q : ℝ) (k : ℕ) :
    Integrable (motionRecord M n j f q k) (runLaw M.toSamplerData n) :=
  (integrable_const _).add (integrable_finsetSum _ fun i _ =>
    motion_payoff_integrable M n j f hf hb i)

variable (hq : 0 ≤ q) (hc : 0 ≤ c)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A)
    (hr : ∀ ω ∈ A, ∀ (o : OrderCode n) (a : Fin (n+1)),
      let X := live M.toSamplerData n ω j
      f ω (X ((victim M.toSamplerData X o).succAbove a)) ≤ q)
    (hd : ∀ ω ∈ A, ∀ s x, replacementTest M s (f ω) x ≤ c * f ω x)

include hf hb hq hc hA hr hd

private theorem motion_record_step (k : ℕ) :
    (∫ ω in A, f ω (birth M.toSamplerData n ω (j+k+1)) ∂runLaw M.toSamplerData n) ≤
      c / (n+1:ℝ) * ∫ ω in A, motionRecord M n j f q k ω ∂runLaw M.toSamplerData n := by
  let D := M.toSamplerData
  have hF := ((completedFiltration D n).mono (Nat.le_add_right j k)).trans
    (completed_le_deletionSigma D n (j+k))
  have hG := (deletionSigma_le_completed_succ D n (j+k)).trans ((completedFiltration D n).le _)
  have hp : Measurable[(deletionSigma D n (j+k)).prod inferInstance]
      (fun p : Noise D n × Point d => f p.1 p.2) :=
    hf.comp (((measurable_id.mono le_rfl hF).comp measurable_fst).prodMk measurable_snd)
  have hbf (ω x) : |f ω x| ≤ 1 := (abs_of_nonneg (hb ω x).1).trans_le (hb ω x).2
  have ht := condExp_seedBirth (RefreshSchedule.gaussian M) n (j+k)
    (fun ω _ => f ω) (fun _ => hp) (fun ω _ => hbf ω)
  simp only [RefreshSchedule.gaussian_birth] at ht
  have hi := motion_record_integrable M n j f hf hb q k
  rw [← setIntegral_condExp hG (motion_payoff_integrable M n j f hf hb k) (hF _ hA),
    ← integral_const_mul]
  refine integral_mono_ae integrable_condExp.integrableOn (hi.restrict.const_mul _) ?_
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem (hG _ (hF _ hA))] with ω hω hw
  refine hω.le.trans ?_
  have hfm : Measurable (f ω) := hf.comp measurable_prodMk_left
  simp only [seedBirthMean,RefreshSchedule.gaussian_live,RefreshSchedule.gaussian_moves,
    refreshProduct_gaussian_eq_replacementTest M _ _ hfm (hbf ω)]
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (motion_survivors M n j f hq ω (fun _ => (hb _ _).1) (hr ω hw) k (ω.2 (j+k)).1) hc)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hd ω hw _ _

private theorem motion_record_bound (k : ℕ) :
    (∫ ω in A, motionRecord M n j f q k ω ∂runLaw M.toSamplerData n) ≤
      population n * q * exp (2 * c * k / population n) * (runLaw M.toSamplerData n).real A := by
  have hn : 0 < population n := by unfold population; positivity
  induction k with
  | zero => simp [motionRecord,smul_eq_mul,mul_comm]
  | succ k ih =>
    have he : motionRecord M n j f q (k+1) = fun ω =>
        motionRecord M n j f q k ω + f ω (birth M.toSamplerData n ω (j+k+1)) := by
      ext ω
      simp [motionRecord,Finset.sum_range_succ,add_assoc]
    rw [he,integral_add (motion_record_integrable M n j f hf hb q k).restrict
      (motion_payoff_integrable M n j f hf hb k).restrict]
    refine (add_le_add le_rfl (motion_record_step M n j f hf hb hq hc A hA hr hd k)).trans ?_
    have ht : (1:ℝ) + c / (n+1:ℝ) ≤ exp (2 * c / population n) := by
      rw [add_comm]
      refine le_trans (add_le_add_left ?_ _) (add_one_le_exp _)
      rw [div_le_div_iff₀ (by positivity) hn]
      unfold population
      nlinarith only [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)]
    rw [← one_add_mul]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_)
    rw [Nat.cast_succ,mul_add,mul_one,add_div,exp_add]
    ring

/-- If a newborn ever has test value at least one, the record sum at
the end dominates one. The seed and the test are on the original row. -/
theorem time_motion_record (k : ℕ) :
    (runLaw M.toSamplerData n).real (A ∩ {ω | ∃ i < k,
      1 ≤ f ω (birth M.toSamplerData n ω (j+i+1))}) ≤
      population n * q * exp (2 * c * k / population n) * (runLaw M.toSamplerData n).real A := by
  let P := runLaw M.toSamplerData n
  let Z := motionRecord M n j f q k
  have hi := motion_record_integrable M n j f hf hb q k
  have hm : MeasurableSet A := (completedFiltration M.toSamplerData n).le j _ hA
  have hp (ω) : 0 ≤ Z ω := add_nonneg (mul_nonneg (by unfold population; positivity) hq)
    (Finset.sum_nonneg fun _ _ => (hb _ _).1)
  have ht : P.real {ω | 1 ≤ A.indicator Z ω} ≤ ∫ ω in A, Z ω ∂P := by
    rw [← integral_indicator hm,← one_mul (P.real _)]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => indicator_nonneg (fun z _ => hp z) ω) (hi.indicator hm) _
  refine (measureReal_mono ?_).trans (ht.trans (motion_record_bound M n j f hf hb hq hc A hA hr hd k))
  rintro ω ⟨hw,i,hit,h⟩
  change 1 ≤ A.indicator Z ω
  rw [indicator_of_mem hw]
  refine h.trans (le_add_of_nonneg_of_le (mul_nonneg (by unfold population; positivity) hq) ?_)
  exact Finset.single_le_sum (f := fun a => f ω (birth M.toSamplerData n ω (j+a+1)))
    (fun _ _ => (hb _ _).1) (Finset.mem_range.mpr hit)

end ParticleReview.Shrinking
