module

public import ParticleModerateBracketFilter
public import ParticleModerateBracketWords
public import HigherWordRecordMoments

/-! # Exponential concentration of the mixed-word records

The moment order can reach a fixed fraction of the population. The shell
cost is controlled by the number of actual copies, including all ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Moderate

variable {d m : ℕ} {M : Model d}

private theorem power_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p : ℕ} (hp : 0 < p)
    (hm : MemLp X p μ) {a : ℝ} (ha : 0 < a)
    (hl : lpNorm X p μ ≤ a * exp (-1)) :
    μ.real {ω | a ≤ |X ω|} ≤ exp (-(p:ℝ)) := by
  have he : lpNorm X p μ ^ p = ∫ ω, ‖X ω‖ ^ p ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      hm.aestronglyMeasurable, ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast]
    exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => pow_nonneg
    (norm_nonneg (X ω)) p) (hm.integrable_norm_pow hp.ne') (a^p)
  rw [← he] at ht
  apply (mul_le_mul_iff_right₀ (pow_pos ha p)).mp
  calc
    _ ≤ a^p * μ.real {ω | a^p ≤ ‖X ω‖^p} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun _ hω =>
        pow_le_pow_left₀ ha.le hω _) (pow_nonneg ha.le p)
    _ ≤ lpNorm X p μ ^ p := ht
    _ ≤ (a * exp (-1))^p := pow_le_pow_left₀ lpNorm_nonneg hl p
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul,mul_neg_one]

theorem coarse_of_moments {X : ∀ n, Noise M.toSamplerData n → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ (n p : ℕ), 0 < p → 2*(p:ℝ) ≤ population n →
      MemLp (X n) p (runLaw M.toSamplerData n) ∧
      lpNorm (X n) p (runLaw M.toSamplerData n) ≤ B*sqrt p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in exponentialRows M, |X z.1 z.2| < ε*sqrt (population z.1) := by
  let a := ε * exp (-1) / (B+1)
  let c := min (1/2) (a^2)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc' : 2*c ≤ 1 := by linarith only [show c ≤ 1/2 from min_le_left ..]
  have hp : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [(hp.const_mul_atTop hc).eventually (eventually_ge_atTop 2)] with n hn
  let p := ⌊c*population n⌋₊
  have hN : 0 < population n := by unfold population; positivity
  have hp0 : 0 < p := Nat.floor_pos.mpr (by linarith)
  have hp' : (p:ℝ) ≤ c*population n := Nat.floor_le (by positivity)
  have hp'' : 2*(p:ℝ) ≤ population n := by
    linarith only [hp',mul_le_mul_of_nonneg_right hc' hN.le]
  have hs : sqrt p ≤ a*sqrt (population n) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hN.le]
    exact ⟨by positivity,hp'.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hN.le)⟩
  obtain ⟨hX,hL⟩ := hm n p hp0 hp''
  have hL' : lpNorm (X n) p (runLaw M.toSamplerData n) ≤ ε*sqrt (population n) * exp (-1) := by
    refine hL.trans ((mul_le_mul (show B ≤ B+1 by linarith) hs (sqrt_nonneg _) (by positivity)).trans_eq ?_)
    unfold a
    field_simp
  change (runLaw M.toSamplerData n).real {ω | ¬ |X n ω| < ε*sqrt (population n)} ≤ _
  simp only [not_lt]
  exact (power_tail hp0 hX (by positivity) hL').trans (Real.exp_le_exp.mpr
    (by unfold p; linarith only [hn,Nat.lt_floor_add_one (c*population n)]))

theorem atom_moment (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n p : ℕ, 0 < p → 2*(p:ℝ) ≤ population n →
      let N := population n
      let X := fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω
      MemLp X p (runLaw M.toSamplerData n) ∧
      lpNorm X p (runLaw M.toSamplerData n) ≤ A * sqrt p := by
  have hl : 0 ≤ log (2*H+3) := Real.log_nonneg (by linarith)
  have hc : 0 < copyExponent (2*H+1) := copyExponent_pos (by positivity)
  refine ⟨(3+log (2*H+3))/copyExponent (2*H+1),by positivity,?_⟩
  intro n p hp hpn N X
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpN : (p:ℝ) ≤ N := by unfold N; linarith
  have hs := Real.one_le_sqrt.mpr hp'
  have hs' := Real.sqrt_le_sqrt hpN
  have hn : 0 < N := by linarith
  have hns : 0 < sqrt N := by positivity
  have hlog := Real.log_le_sub_one_of_pos hns
  rw [Real.log_sqrt hn.le] at hlog
  refine ⟨(lpNorm_scaled_historicalAtomMaximum_le_order M n p hp hH).1,
    (lpNorm_scaled_historicalAtomMaximum_le_log_order M n p hp hH).trans ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  rw [← add_div,div_le_iff₀ hns]
  have hsq : (p:ℝ) ≤ sqrt p * sqrt N := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)] using
      mul_le_mul_of_nonneg_left hs' (sqrt_nonneg p)
  have hh : 1 ≤ sqrt p * sqrt N := hp'.trans hsq
  linarith only [hsq,hlog,mul_le_mul_of_nonneg_left hh hl,
    mul_le_mul_of_nonneg_right hs hns.le]

theorem bracket_record_moment [NeZero m] (M : Model d) {H : ℝ} (hH : 0 ≤ H) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n p : ℕ, 0 < p → 2*(p:ℝ) ≤ population n →
      ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (i₁ : Fin m), F i₁ = (fun _ => 1) →
        let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F j n ω t
        MemLp X p (runLaw M.toSamplerData n) ∧
        lpNorm X p (runLaw M.toSamplerData n) ≤ B*sqrt p := by
  obtain ⟨A,hA,ha⟩ := atom_moment M hH
  obtain ⟨B,hB,hb⟩ := orbit_moment (m := m) M hH
  let a := wordOrbitDriftCoefficient H * H
  have hpos : 0 ≤ wordOrbitDriftCoefficient H := by unfold wordOrbitDriftCoefficient; positivity
  have hap : 0 ≤ a := mul_nonneg hpos hH
  refine ⟨exp a*(B*(((j:ℝ)+1)^2+2*((j:ℝ)+1)*a+a^2+a)+H*(A+3/sqrt 2)),by positivity,?_⟩
  intro n p hp hpn F hF bf i₁ h₁ X
  obtain ⟨hm,he⟩ := wordOrbitDriftError_moments_of_atom M n p hp hH (ha n p hp hpn)
  have hp' : 1 ≤ sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
  have hle : lpNorm (wordOrbitDriftError M n H) p (runLaw M.toSamplerData n) ≤
      H*(A+3/sqrt 2)*sqrt p := by
    apply he.trans
    linarith only [mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ H*(3/sqrt 2))]
  obtain ⟨hmem,hn⟩ := wordOrbitRecord_moment_of_recursion_order
    (by exact_mod_cast hp : 1 ≤ (p:ENNReal)) M hF bf n hH hpos
    (show 0 ≤ B*sqrt p by positivity) (by positivity : 0 ≤ H*(A+3/sqrt 2)*sqrt p)
    _ hm hle (wordOrbitDriftError_nonneg M n hH) (hb n p hp hpn F hF bf)
    (fun k ω _ ht => intervalIntegrable_wordOrbitRecord M hF bf k n ω ht.1)
    (fun k ω _ ht => wordOrbitRecord_drift_recursion M hF bf i₁ h₁ k n ω ht) j
  exact ⟨hmem,hn.trans_eq (by unfold a; ring)⟩

end ParticleReview.Moderate
