module

public import ParticleFamily
public import ParticleSeed
import Mathlib.Analysis.MeanInequalitiesPow

/-! # G1, Step 1. Polynomial moments of a single initial family

The new record is charged to its chosen seed, including a move away from that
seed. The conditional success fraction counts all survivors after the order
has been drawn. No exchangeability of the live positions is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem measurable_survivorIn (n k : ℕ) (a : Label n) :
    Measurable[deletionSigma M.toSamplerData n k]
      (fun ω j => if survivorFamily S n k ω j = a then (1:ℝ) else 0) :=
  (measurable_of_countable (fun x : Fin (n+1) → Label n => fun j =>
    if x j = a then (1:ℝ) else 0)).comp (measurable_survivorFamily S n k)

/-- The conditional probability of a seed from family a equals the proportion
of surviving labels in that family, with tied labels retained. -/
theorem condExp_familyIncrement (n k : ℕ) (a : Label n) :
    (runLaw M.toSamplerData n)[familyIncrement S n k a | deletionSigma M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] fun ω => familySurvivorCount S n k a ω / (n+1 : ℝ) :=
  condExp_seedCode M n k _ (measurable_survivorIn S n k a) (C := 1)
    (fun _ _ => by split <;> norm_num)

theorem condExp_familyIncrement_le (n k : ℕ) (a : Label n) :
    (runLaw M.toSamplerData n)[familyIncrement S n k a | deletionSigma M.toSamplerData n k]
      ≤ᵐ[runLaw M.toSamplerData n] fun ω => familyRecordCount S n k a ω / (n+1 : ℝ) := by
  filter_upwards [condExp_familyIncrement S n k a] with ω h
  exact h.trans_le (div_le_div_of_nonneg_right ((familySurvivorCount_le_live S n k a ω).trans
    (familyLiveCount_le_record S n k a ω)) (by positivity))

private theorem power_increment {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    x*((x+1)^p-x^p) ≤ (2^p-1)*x^p := by
  have h0 := zero_le_one.trans hx
  induction p with
  | zero => simp
  | succ p ih =>
    have ha := sub_nonneg.mpr (pow_le_pow_left₀ h0 (by linarith : x ≤ x+1) p)
    calc
      _ = (x+1)*(x*((x+1)^p-x^p)) + x*x^p := by rw [pow_succ,pow_succ]; ring
      _ ≤ 2*x*((2^p-1)*x^p) + x*x^p := by
        gcongr
        · linarith
      _ = _ := by rw [pow_succ,pow_succ]; ring

theorem integrable_familyRecordCount_pow (n k : ℕ) (a : Label n) (p : ℕ) :
    Integrable (fun ω => familyRecordCount S n k a ω ^ p) (runLaw M.toSamplerData n) := by
  have hm := (measurable_familyRecordCount S n k a).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl
  apply Integrable.of_bound (hm.pow_const p).aestronglyMeasurable ((1+k:ℝ)^p)
  refine ae_of_all _ fun ω => ?_
  obtain ⟨hl,hu⟩ := familyRecordCount_bounds S n k a ω
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl) _)]
  exact pow_le_pow_left₀ (zero_le_one.trans hl) hu p

/-- The exact conditional increment of every integer power before taking a
bound. The family may already be extinct, in which case its second term is zero. -/
theorem condExp_familyRecordCount_pow (n k : ℕ) (a : Label n) (p : ℕ) :
    (runLaw M.toSamplerData n)[fun ω => familyRecordCount S n (k+1) a ω ^ p |
      deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] fun ω =>
        let x := familyRecordCount S n k a ω
        x^p + familySurvivorCount S n k a ω * ((x+1)^p-x^p) / (n+1:ℝ) := by
  let D := familyRecordCount S n k a
  let I := fun ω j => if survivorFamily S n k ω j = a then (1:ℝ) else 0
  let F := fun ω j => (D ω + I ω j)^p
  have hD := (measurable_familyRecordCount S n k a).mono
    (completed_le_deletionSigma M.toSamplerData n k) le_rfl
  have hI := measurable_survivorIn S n k a
  have hF : Measurable[deletionSigma M.toSamplerData n k] F := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
    exact Measurable.of_eval fun j => (hD.add ((measurable_pi_apply j).comp hI)).pow_const _
  have hB (ω j) : |F ω j| ≤ ((1+k:ℝ)+1)^p := by
    have hd : D ω ∈ Icc 1 (1+k : ℝ) := familyRecordCount_bounds S n k a ω
    have hi : I ω j ∈ Icc (0:ℝ) 1 := by dsimp [I]; split <;> norm_num
    have hn := add_nonneg (zero_le_one.trans hd.1) hi.1
    rw [show F ω j = (D ω + I ω j)^p from rfl, abs_of_nonneg (pow_nonneg hn _)]
    exact pow_le_pow_left₀ hn (add_le_add hd.2 hi.2) _
  simp_rw [familyRecordCount_succ]
  refine (condExp_seedCode M n k F hF hB).trans ?_
  refine ae_of_all _ fun ω => ?_
  have he (j) : F ω j = D ω^p + I ω j * ((D ω+1)^p - D ω^p) := by
    dsimp only [F,I]
    split <;> ring
  change (∑ j, F ω j) / (n+1 : ℝ) = D ω^p + (∑ j, I ω j)*((D ω+1)^p-D ω^p)/(n+1:ℝ)
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.sum_mul,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp

theorem integral_familyRecordCount_pow_step (n k : ℕ) (a : Label n) (p : ℕ) :
    (∫ ω, familyRecordCount S n (k+1) a ω ^ p ∂runLaw M.toSamplerData n) ≤
      (1+(2^p-1)/(n+1:ℝ)) * ∫ ω, familyRecordCount S n k a ω ^ p ∂runLaw M.toSamplerData n := by
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  rw [← integral_condExp hG,← integral_const_mul]
  apply integral_mono_ae integrable_condExp ((integrable_familyRecordCount_pow S n k a p).const_mul _)
  filter_upwards [condExp_familyRecordCount_pow S n k a p] with ω hω
  rw [hω]
  let x := familyRecordCount S n k a ω
  have hx : 1 ≤ x := (familyRecordCount_bounds S n k a ω).1
  have hs : familySurvivorCount S n k a ω ≤ x :=
    (familySurvivorCount_le_live S n k a ω).trans (familyLiveCount_le_record S n k a ω)
  have hi := sub_nonneg.mpr (pow_le_pow_left₀ (zero_le_one.trans hx) (by linarith : x ≤ x+1) p)
  have h := (mul_le_mul_of_nonneg_right hs hi).trans (power_increment hx p)
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n+1:ℝ)))).trans_eq ?_
  dsimp only [x]
  ring

theorem familyRecordCount_moment (n k : ℕ) (a : Label n) (p : ℕ) :
    (∫ ω, familyRecordCount S n k a ω ^ p ∂runLaw M.toSamplerData n) ≤
      Real.exp (k * ((2^p-1)/(n+1:ℝ))) := by
  have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p)
  induction k with
  | zero => simp [familyRecordCount]
  | succ k ih =>
    have h := integral_familyRecordCount_pow_step S n k a p
    let c := (2^p-1)/(n+1:ℝ)
    have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp) (by positivity)
    have he : 1+c ≤ Real.exp c := by rw [add_comm]; exact Real.add_one_le_exp _
    apply h.trans
    change (1+c) * _ ≤ Real.exp (↑(k+1:ℕ)*c)
    rw [Nat.cast_succ,add_mul _ _ c,one_mul,Real.exp_add,mul_comm (Real.exp _)]
    exact (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1+c)).trans
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)

/-- G1 Step 1 works for each deterministic initial label under every schedule.
Neither reversibility nor a uniform choice of victims is needed. -/
theorem familyRecordCount_moments {H : ℝ} (hH : 0 ≤ H) (p : ℕ) (n : ℕ) (a : Label n) :
    (∫ ω, familyRecordCount S n (completed n H) a ω ^ p ∂runLaw M.toSamplerData n) ≤
      Real.exp (2*H*(2^p-1)) := by
  apply (familyRecordCount_moment S n _ a p).trans
  apply Real.exp_le_exp.mpr
  have hN : 0 < population n := by dsimp [population]; positivity
  have hk : (completed n H : ℝ) ≤ population n * H := Nat.floor_le (mul_nonneg hN.le hH)
  have hd : (completed n H : ℝ)/(n+1:ℝ) ≤ 2*H := by
    rw [div_le_iff₀ (by positivity)]
    apply hk.trans
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH]
  rw [← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

/-- The family average retains every founder, including extinct ones. -/
theorem familyRecordCount_average_moments {H : ℝ} (hH : 0 ≤ H) (p : ℕ) (n : ℕ) :
    Integrable (fun ω => (∑ a, familyRecordCount S n (completed n H) a ω ^ p) / population n)
      (runLaw M.toSamplerData n) ∧
    (∫ ω, (∑ a, familyRecordCount S n (completed n H) a ω ^ p) / population n
      ∂runLaw M.toSamplerData n) ≤ Real.exp (2*H*(2^p-1)) := by
  have hN : 0 < population n := by dsimp [population]; positivity
  have hi (a : Label n) (_ : a ∈ Finset.univ) := integrable_familyRecordCount_pow S n (completed n H) a p
  refine ⟨(integrable_finsetSum _ hi).div_const _, ?_⟩
  rw [integral_div,integral_finsetSum _ hi,div_le_iff₀ hN]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => familyRecordCount_moments S hH p n a)).trans_eq
  simp [Label,population,mul_comm]

/-- Jensen's inequality controls all integer powers of the family average. -/
theorem familyRecordCount_average_pow {H : ℝ} (hH : 0 ≤ H) (p q : ℕ) (n : ℕ) :
    let X := fun ω => (∑ a, familyRecordCount S n (completed n H) a ω ^ p) / population n
    Integrable (fun ω => X ω ^ q) (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ^ q ∂runLaw M.toSamplerData n) ≤ Real.exp (2*H*(2^(p*q)-1)) := by
  intro X
  let Y := fun ω => (∑ a, familyRecordCount S n (completed n H) a ω ^ (p*q)) / population n
  have hN : 0 < population n := by dsimp [population]; positivity
  have hw : (∑ _ : Label n, (population n)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card (Label n):ℝ) = population n by simp [Label,population], mul_inv_cancel₀ hN.ne']
  have hpos (ω) (a : Label n) : 0 ≤ familyRecordCount S n (completed n H) a ω ^ p :=
    pow_nonneg (zero_le_one.trans (familyRecordCount_bounds S n _ _ ω).1) p
  have hdom (ω) : ‖X ω ^ q‖ ≤ Y ω := by
    have hx : 0 ≤ X ω := div_nonneg (Finset.sum_nonneg (fun a _ => hpos ω a)) hN.le
    rw [Real.norm_of_nonneg (pow_nonneg hx _)]
    have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (population n)⁻¹)
      (fun a => familyRecordCount S n (completed n H) a ω ^ p) (fun _ _ => by positivity)
      hw (fun a _ => hpos ω a) q
    simpa only [X,Y,← Finset.mul_sum,← pow_mul,div_eq_inv_mul] using hj
  obtain ⟨hy,hb⟩ := familyRecordCount_average_moments S hH (p*q) n
  have hx : Integrable X (runLaw M.toSamplerData n) := (familyRecordCount_average_moments S hH p n).1
  have hi := hy.mono' (hx.aestronglyMeasurable.pow q) (ae_of_all _ hdom)
  exact ⟨hi,(integral_mono hi hy (fun ω => (le_abs_self _).trans (hdom ω))).trans hb⟩

end ParticleReview
