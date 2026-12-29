module

public import ParticleAdaptivePhysical
public import InitialCompanions

/-! # G5.46 at the original initial cloud

No birth has occurred at zero. These identities and moment bounds hold for
every adaptive rule, independently of how it selects the later moves. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Real
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) (n : ℕ)

theorem cutoffAt_current_zero (ω : Noise M.toSamplerData n) :
    S.cutoffAt .current n ω 0 = NestedSampling.currentMass M n ω 0 := by
  simp only [cutoffAt,completed,mul_zero,Nat.floor_zero]
  rfl

theorem unitCutValue_zero (ω : Noise M.toSamplerData n) :
    S.unitCutValue n ω 0 = 0 := by
  rw [S.unitCutValue_eq n ω le_rfl]
  simp [recordAt,recordMean,completed,r,cutTest,M.mass_lt_one,liveMean,Label,
    show (n : ℝ) + 2 ≠ 0 by positivity]

theorem revealed_zero (ω : Noise M.toSamplerData n) :
    S.cutoffAt .revealed n ω 0 = 1 ∧ -log (S.cutoffAt .revealed n ω 0) = 0 ∧
    S.scaledMass .revealed n ω 0 = 0 ∧ S.scaledLogClock .revealed n ω 0 = 0 := by
  simp [scaledMass,scaledLogClock,cutoffAt,completed,r]

/-- The current cutoff at zero is the maximum of N independent uniform masses. -/
theorem initialMass_cdf {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | S.cutoffAt .current n ω 0 ≤ a} = a ^ (n + 2) := by
  simp_rw [S.cutoffAt_current_zero]
  exact runLaw_real_currentMass_zero_le M n ha

theorem initialLogClock_law :
    HasLaw (fun ω => -log (S.cutoffAt .current n ω 0)) (expMeasure (population n))
      (runLaw M.toSamplerData n) := by
  simp_rw [S.cutoffAt_current_zero]
  exact hasLaw_currentClock_zero M n

/-- Exact Lᵖ norm of the initial scaled clock and the corresponding upper
bound for the scaled mass. The comparison uses 1 − q ≤ −log q for q > 0. -/
theorem initialMass_clock_moments (p : ℕ) (hp : 0 < p) :
    let μ := runLaw M.toSamplerData n
    let R := fun ω => S.scaledMass .current n ω 0
    let L := fun ω => S.scaledLogClock .current n ω 0
    MemLp R p μ ∧ MemLp L p μ ∧ lpNorm R p μ ≤ lpNorm L p μ ∧
      lpNorm L p μ = (p.factorial : ℝ) ^ ((p : ℝ)⁻¹) / sqrt (population n) := by
  intro μ R L
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hs := sqrt_pos.mpr hN
  have hm : AEStronglyMeasurable R μ := (S.measurable_scaledMass .current n 0).aestronglyMeasurable
  have hl : AEStronglyMeasurable L μ := (S.measurable_scaledLogClock .current n 0).aestronglyMeasurable
  have hle : ∀ᵐ ω ∂μ, ‖R ω‖ ≤ L ω := by
    filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
    dsimp only [R,L,scaledMass,scaledLogClock]
    rw [S.cutoffAt_current_zero,r,neg_zero,exp_zero,sub_zero,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg hs.le,abs_of_nonpos (sub_nonpos.mpr hω.2)]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_sub_one_of_pos hω.1)) hs.le
  have he (ω) : ‖L ω‖ = sqrt N * (-log (NestedSampling.currentMass M n ω 0)) := by
    have hu := S.currentMass_bounds n ω 0
    dsimp only [L,scaledLogClock]
    rw [S.cutoffAt_current_zero,sub_zero]
    exact Real.norm_of_nonneg (mul_nonneg hs.le (neg_nonneg.mpr (log_nonpos hu.1 hu.2)))
  obtain ⟨hi,hval⟩ := initial_currentClock_moment M n p
  have hL : MemLp L p μ := by
    apply (integrable_norm_rpow_iff hl (by positivity : (p:ENNReal) ≠ 0) (by simp)).mp
    simpa only [ENNReal.toReal_natCast,rpow_natCast,he,mul_pow] using hi.const_mul (sqrt N ^ p)
  refine ⟨hL.mono' hm hle,hL,?_,?_⟩
  · rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono hL.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hle)
  · rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hl, ENNReal.toReal_natCast]
    simp only [rpow_natCast,he,mul_pow,integral_const_mul,μ,hval]
    have hscale : sqrt N ^ p * (p.factorial / N ^ p) = p.factorial / sqrt N ^ p := by
      conv_lhs => rhs; rhs; lhs; rw [← Real.mul_self_sqrt hN.le]
      rw [mul_pow]
      field_simp
    change (sqrt N ^ p * (p.factorial / N ^ p)) ^ ((p : ℝ)⁻¹) = _
    rw [hscale,Real.div_rpow (by positivity) (by positivity),Real.pow_rpow_inv_natCast hs.le hp.ne']

/-- Integrating a power of the maximum against its initial exponential clock. -/
private theorem initialMass_power (k : ℕ) :
    (∫ ω, S.cutoffAt .current n ω 0 ^ k ∂runLaw M.toSamplerData n) =
      population n / (population n + k) := by
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have h := (S.initialLogClock_law n).integral_comp (f := fun x => exp (-(k : ℝ) * x))
    (by fun_prop)
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [ae_currentMass_zero_mem_Ioc M n] with ω hω
    dsimp only [Function.comp_apply]
    rw [S.cutoffAt_current_zero,neg_mul_neg,exp_nat_mul,exp_log hω.1]
  change (∫ x : ℝ, exp (-(k : ℝ) * x) ∂volume.withDensity (exponentialPDF N)) = N / (N + k)
  have hm : Measurable (exponentialPDF N) := (measurable_exponentialPDFReal N).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (x : ℝ) : (exponentialPDF N x).toReal • exp (-(k : ℝ) * x) =
      (Ici (0 : ℝ)).indicator (fun y => N * exp (-(N + k) * y)) x := by
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, ENNReal.toReal_ofReal (by positivity),
        indicator_of_mem (s := Ici (0 : ℝ)) hx, smul_eq_mul, mul_assoc, ← exp_add]
      ring_nf
    · rw [exponentialPDF_of_neg (lt_of_not_ge hx), ENNReal.toReal_zero, zero_smul,
        indicator_of_notMem (s := Ici (0 : ℝ)) hx]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity))]
  simp only [mul_zero, exp_zero, div_eq_mul_inv, inv_neg, neg_mul_neg, one_mul]

/-- The mixed moments satisfy M(k,p+1) = M(k,p) − M(k+1,p). -/
private theorem initialMass_mixed (p k : ℕ) :
    (∫ ω, S.cutoffAt .current n ω 0 ^ k * (1 - S.cutoffAt .current n ω 0) ^ p
        ∂runLaw M.toSamplerData n) =
      population n * (n+1+k).factorial * p.factorial / ((n+1+k+p+1).factorial : ℝ) := by
  have hN : 0 < population n := by unfold population; positivity
  induction p generalizing k with
  | zero =>
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one, Nat.add_zero]
    rw [S.initialMass_power, Nat.factorial_succ (n+1+k), Nat.cast_mul]
    have ha : ((n+1+k+1 : ℕ) : ℝ) = population n + k := by unfold population; push_cast; ring
    rw [ha]
    field_simp
  | succ p ih =>
    let q := fun ω => S.cutoffAt .current n ω 0
    have hi (j : ℕ) := Integrable.of_integral_ne_zero ((ih j).trans_ne (by positivity))
    have he (ω) : q ω ^ k * (1 - q ω) ^ (p+1) =
        q ω ^ k * (1 - q ω) ^ p - q ω ^ (k+1) * (1 - q ω) ^ p := by
      rw [pow_succ, pow_succ]; ring
    simp_rw [show ∀ ω, S.cutoffAt .current n ω 0 = q ω from fun _ => rfl, he]
    rw [integral_sub (hi k) (hi (k+1)), ih k, ih (k+1)]
    rw [show n+1+(k+1)+p+1 = n+1+k+p+1+1 by omega,
      show n+1+k+(p+1)+1 = n+1+k+p+1+1 by omega, Nat.factorial_succ (n+1+k+p+1),
      show n+1+(k+1) = n+1+k+1 by omega, Nat.factorial_succ (n+1+k), Nat.factorial_succ p]
    push_cast
    field_simp
    ring

/-- G5.46. The exact pth moment of the gap to one is p! N! / (N+p)!. -/
theorem initialMass_gap_moment (p : ℕ) :
    (∫ ω, (1 - S.cutoffAt .current n ω 0) ^ p ∂runLaw M.toSamplerData n) =
      (p.factorial : ℝ) * (n+2).factorial / ((n+2+p).factorial : ℝ) := by
  have h := S.initialMass_mixed n p 0
  simp only [pow_zero,one_mul,Nat.add_zero] at h
  rw [h, show n+1+p+1 = n+2+p by omega, Nat.factorial_succ (n+1), Nat.cast_mul]
  unfold population
  push_cast
  ring

end ParticleReview.AdaptiveRule
