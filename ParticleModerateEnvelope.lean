module

public import ParticleModerateFitLimit
import all ParticleLateScoreFamily

/-! # Growth of the family envelope in each integer moment

The sum of historical counts is N+k on every stream. Interpolate that
identity with the rising factorial of order 3p before taking the p-norm.
The growth exponent 7/4 is independent of p.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p : ℕ}

theorem fit_mem (hp : 0 < p) (hm : AEStronglyMeasurable X μ)
    (hi : Integrable (fun ω => |X ω|^p) μ) : MemLp X p μ := by
  apply (integrable_norm_rpow_iff hm (by positivity) (by simp)).mp
  simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using hi

theorem fit_const_mul {c : ℝ} (hc : 0 ≤ c) :
    lpNorm (fun ω => c * X ω) p μ = c * lpNorm X p μ := by
  simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc]
    using (lpNorm_const_smul (p := (p:ENNReal)) c X μ)

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {t : ℝ} {n : ℕ}

private theorem cubed_lp (hp : 0 < p) (hn : 15 ≤ n) (ht : 0 ≤ t) :
    let A := familyEnvelope S t 3 n
    let μ := runLaw M.toSamplerData n
    MemLp A p μ ∧ lpNorm A p μ ≤ ((3*p).factorial:ℝ)*exp (13/4*t) := by
  intro A μ
  let k := completed n t
  have hN : 0 < population n := by unfold population; positivity
  have hk : (k:ℝ) ≤ population n * t := Nat.floor_le (mul_nonneg hN.le ht)
  have hu : (k:ℝ)*3/(n+1:ℝ) ≤ 13/4*t := by
    rw [div_le_iff₀ (by positivity)]
    have hn' : (15:ℝ) ≤ n := by exact_mod_cast hn
    unfold population at hk
    linarith only [ht,hk,mul_le_mul_of_nonneg_right hn' ht]
  have iA : Integrable A μ := (familyRecordCount_average_moments S ht 3 n).1
  have ip : Integrable (fun ω => |A ω|^p) μ := by
    simp only [A,abs_of_nonneg (familyEnvelope_nonneg ..)]
    exact (familyRecordCount_average_pow S ht 3 p n).1
  have hm := fit_mem hp iA.aestronglyMeasurable ip
  refine ⟨hm,le_of_pow_le_pow_left₀ hp.ne' (by positivity) ?_⟩
  rw [fit_power hp hm,mul_pow,← exp_nat_mul]
  let Y := familyEnvelope S t (3*p) n
  have hy : Integrable Y μ := (familyRecordCount_average_moments S ht (3*p) n).1
  have hw : (∑ _ : Label n, (population n)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card (Label n):ℝ) = population n by simp [Label,population],
      mul_inv_cancel₀ hN.ne']
  have hd (ω) : |A ω|^p ≤ Y ω := by
    rw [abs_of_nonneg (familyEnvelope_nonneg ..)]
    have hj := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (population n)⁻¹)
      (fun a => familyRecordCount S n k a ω ^ 3) (fun _ _ => by positivity)
      hw (fun a _ => pow_nonneg (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1) _) p
    simpa only [A,Y,k,familyEnvelope,← Finset.mul_sum,← pow_mul,div_eq_inv_mul] using hj
  refine (integral_mono ip hy hd).trans ?_
  have hi (a : Label n) (_ : a ∈ Finset.univ) := integrable_familyRecordCount_pow S n k a (3*p)
  unfold Y familyEnvelope
  rw [integral_div,integral_finsetSum _ hi,div_le_iff₀ hN]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => family_moment S n k a (3*p))).trans
  rw [Finset.sum_const,nsmul_eq_mul,show ((Finset.univ : Finset (Label n)).card:ℝ) =
    population n by simp [Label,population],mul_comm (_^p * _)]
  apply mul_le_mul_of_nonneg_left _ hN.le
  have h1 : (1:ℝ) ≤ (3*p).factorial := by exact_mod_cast Nat.factorial_pos (3*p)
  apply mul_le_mul (le_self_pow₀ h1 hp.ne') (exp_le_exp.mpr _) (exp_pos _).le (by positivity)
  push_cast
  rw [show (k:ℝ)*(3*p)/(n+1:ℝ) = p*(k*3/(n+1:ℝ)) by ring]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem family_second_lp (hp : 0 < p) (hn : 15 ≤ n) (ht : 0 ≤ t) :
    let A := familyEnvelope S t 2 n
    let μ := runLaw M.toSamplerData n
    MemLp A p μ ∧ lpNorm A p μ ≤ (8+((3*p).factorial:ℝ))*exp (7/4*t) := by
  intro A μ
  let k := completed n t
  let D := exp (13/8*t)
  let J := D*(8*exp (t/8))
  have hd : 0 < D := exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hk : (k:ℝ) ≤ population n * t := Nat.floor_le (mul_nonneg hN.le ht)
  have hfirst : (population n + k) / population n ≤ 8 * exp (t/8) := by
    rw [div_le_iff₀ hN]
    linarith only [hN,hk,mul_le_mul_of_nonneg_right (add_one_le_exp (t/8)) hN.le]
  let Y := familyEnvelope S t 3 n
  have hpoint (ω) : ‖A ω‖ ≤ J + D⁻¹ * Y ω := by
    rw [Real.norm_eq_abs,abs_of_nonneg (familyEnvelope_nonneg ..),← div_eq_inv_mul]
    have hsplit (a : Label n) (_ : a ∈ Finset.univ) :=
      split_sq (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1) hd
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hsplit) hN.le).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_familyRecordCount,← Finset.sum_div,
      add_div,mul_div_assoc,div_right_comm _ D]
    exact add_le_add (mul_le_mul_of_nonneg_left hfirst hd.le) le_rfl
  obtain ⟨hm,hl⟩ := cubed_lp S hp hn ht
  have hi : MemLp (fun _ : Noise M.toSamplerData n => J) p μ := memLp_const _
  have hw := hi.add (hm.const_mul D⁻¹)
  have ha : Integrable A μ := (familyRecordCount_average_moments S ht 2 n).1
  refine ⟨hw.mono' ha.aestronglyMeasurable (ae_of_all _ hpoint),
    (lpNorm_mono_real hw hpoint).trans ((lpNorm_add_le hi (by exact_mod_cast hp)).trans ?_)⟩
  rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,one_rpow,mul_one,
    Real.norm_eq_abs,abs_of_nonneg (by unfold J; positivity : 0 ≤ J),fit_const_mul (inv_nonneg.mpr hd.le),
    add_mul]
  apply add_le_add
  · unfold J D
    rw [mul_left_comm,← exp_add]
    exact le_of_eq (by ring_nf)
  refine (mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hd.le)).trans ?_
  unfold D
  rw [mul_left_comm,← div_eq_inv_mul,← exp_sub]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end ParticleReview.Shrinking
