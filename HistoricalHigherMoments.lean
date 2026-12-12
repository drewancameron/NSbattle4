module

public import SourceRemainder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Higher moments of historical maxima and the positive terminal remainder (G4.15–17) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling

/-- A unit exponential upper tail controls every positive integer moment by p!.
The tail also proves integrability even without a separate row envelope. -/
theorem integral_pow_le_factorial_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (p : ℕ) (hp : 0 < p) (hm : Measurable X)
    (hn : ∀ ω, 0 ≤ X ω) (ht : ∀ u, 0 < u → μ.real {ω | u < X ω} ≤ exp (-u)) :
    Integrable (fun ω => (X ω)^p) μ ∧ (∫ ω, (X ω)^p ∂μ) ≤ (p.factorial : ℝ) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hfactor : (∫ t : ℝ in Ioi 0, exp (-(t^(p:ℝ)⁻¹))) = (p.factorial : ℝ) := by
    rw [integral_exp_neg_rpow (inv_pos.mpr hp'),one_div,inv_inv,Gamma_nat_eq_factorial]
  have hpos : 0 < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hI : IntegrableOn (fun t : ℝ => exp (-(t^(p:ℝ)⁻¹))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (hfactor.trans_ne hpos.ne')
  have hn' : 0 ≤ᵐ[μ] fun ω => (X ω)^p := ae_of_all _ fun ω => pow_nonneg (hn ω) _
  have hL : (∫⁻ ω, ENNReal.ofReal ((X ω)^p) ∂μ) ≤ ENNReal.ofReal (p.factorial : ℝ) := by
    rw [lintegral_eq_lintegral_meas_lt μ hn' (hm.pow_const p).aemeasurable, ← hfactor,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => exp_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht'
    have hpT := ht (t^(p:ℝ)⁻¹) (rpow_pos_of_pos ht' _)
    have hsub : {ω | t < (X ω)^p} ⊆ {ω | t^(p:ℝ)⁻¹ < X ω} := by
      intro ω hω
      have h := rpow_lt_rpow ht'.le hω (inv_pos.mpr hp')
      rwa [← rpow_natCast,← rpow_mul (hn ω),mul_inv_cancel₀ hp'.ne',rpow_one] at h
    have h := (measureReal_mono (μ := μ) hsub).trans hpT
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h
  have hi : Integrable (fun ω => (X ω)^p) μ := ⟨(hm.pow_const p).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn').mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn'] at hL
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hpos.le).mp hL⟩

/-- The Lᵖ size of the positive exponential excess in G4.15. -/
theorem lpNorm_le_nat_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (p : ℕ) (hp : 0 < p) (hm : Measurable X)
    (hn : ∀ ω, 0 ≤ X ω) (ht : ∀ u, 0 < u → μ.real {ω | u < X ω} ≤ exp (-u)) :
    MemLp X p μ ∧ lpNorm X p μ ≤ p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hp₀ : (p:ENNReal) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨hi,hfac⟩ := integral_pow_le_factorial_of_exp_tail p hp hm hn ht
  have hnorm (ω) : ‖X ω‖ = X ω := Real.norm_of_nonneg (hn ω)
  refine ⟨(integrable_norm_rpow_iff hm.aestronglyMeasurable hp₀ (by simp)).mp ?_, ?_⟩
  · simpa only [hnorm,ENNReal.toReal_natCast,rpow_natCast] using hi
  · rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ (by simp) hm.aestronglyMeasurable]
    simp only [hnorm,ENNReal.toReal_natCast,rpow_natCast]
    have hpow := hfac.trans (show (p.factorial:ℝ) ≤ (p:ℝ)^p by exact_mod_cast Nat.factorial_le_pow p)
    have h := rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (hn ω) _) hpow (inv_nonneg.mpr hp'.le)
    rwa [← rpow_natCast,← rpow_mul hp'.le,mul_inv_cancel₀ hp'.ne',rpow_one] at h

/-- An affine exponential tail yields its intercept plus p times its slope
in the Lᵖ norm. The slope may vanish. -/
theorem lpNorm_le_add_mul_nat_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (p : ℕ) (hp : 0 < p) (hm : Measurable X)
    (hn : ∀ ω, 0 ≤ X ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ u, 0 < u → μ.real {ω | a+b*u < X ω} ≤ exp (-u)) :
    MemLp X p μ ∧ lpNorm X p μ ≤ a+b*p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have h₁ : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  have hpos (s : ℝ) (hs : b ≤ s) (hs' : 0 < s) :
      MemLp X p μ ∧ lpNorm X p μ ≤ a+s*p := by
    let Q (ω : Ω) := max ((X ω-a)/s) 0
    have hQ : Measurable Q := ((hm.sub_const _).div_const _).max measurable_const
    have htail (u : ℝ) (hu : 0 < u) : μ.real {ω | u < Q ω} ≤ exp (-u) := by
      apply (measureReal_mono (μ := μ) ?_).trans (ht u hu)
      intro ω hω
      have h' : u < (X ω - a)/s := (lt_max_iff.mp hω).resolve_right (not_lt.mpr hu.le)
      have h := (lt_div_iff₀ hs').mp h'
      change a+b*u < X ω
      nlinarith [mul_le_mul_of_nonneg_right hs hu.le]
    obtain ⟨hQl,hQp⟩ := lpNorm_le_nat_of_exp_tail p hp hQ (fun _ => le_max_right _ _) htail
    let Y := (fun _ : Ω => a) + s • Q
    have hY : MemLp Y p μ := (memLp_const a).add (hQl.const_smul s)
    have hdom (ω) : ‖X ω‖ ≤ Y ω := by
      rw [Real.norm_of_nonneg (hn ω)]
      have h := mul_le_mul_of_nonneg_right (le_max_left ((X ω-a)/s) 0) hs'.le
      rw [div_mul_cancel₀ _ hs'.ne'] at h
      change X ω ≤ a+s*max ((X ω-a)/s) 0
      linarith
    refine ⟨hY.mono' hm.aestronglyMeasurable (ae_of_all _ hdom), (lpNorm_mono_real hY hdom).trans ?_⟩
    calc
      _ ≤ lpNorm (fun _ : Ω => a) p μ + lpNorm (s • Q) p μ := lpNorm_add_le (memLp_const a) h₁
      _ ≤ a+s*p := by
        simp only [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hs'.le]
        simpa [Real.norm_eq_abs,abs_of_nonneg ha,hp.ne'] using
          add_le_add_right (mul_le_mul_of_nonneg_left hQp hs'.le) a
  refine ⟨(hpos (b+1) (by linarith) (by linarith)).1,le_of_forall_pos_le_add fun ε hε => ?_⟩
  have hεp := div_pos hε hp'
  exact (hpos (b+ε/p) (by linarith) (by linarith)).2.trans_eq (by
    rw [add_mul,div_mul_cancel₀ _ hp'.ne']; ring)

variable {d : ℕ}

/-- First line of G4.15. The historical record includes all initial positions
and all k births, counted with multiplicity under the actual row law. -/
theorem recordMean_family_lpNorm_le (M : Model d) (n k p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) (hk : k ≤ ⌈population n*H⌉₊) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → Point d → ℝ) (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i)
    {B : ℝ} (hb : ∀ i x, w i x ≤ B) {a : ℝ} (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a) :
    let K := historyConcentrationConstant M H
    let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean M n ω k (w i))
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      2*K*a + K*B/population n * (log (Fintype.card ι) + p) := by
  classical
  intro K X
  let μ := runLaw M.toSamplerData n
  let N := population n
  let L : ℝ := Fintype.card ι
  let s := K*B/N
  let h := log L
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hK : 0 < K := exp_pos _
  have hB : 0 ≤ B := (hn (Classical.arbitrary ι) 0).trans (hb _ _)
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hK.le hB) hN.le
  have ha' : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hcard : 1 ≤ L := by dsimp [L]; exact_mod_cast Fintype.card_pos (α := ι)
  have hh : 0 ≤ h := log_nonneg hcard
  have hVm (i : ι) : Measurable (fun ω => recordMean M n ω k (w i)) := by
    simp only [recordMean,liveMean,live]
    exact ((Finset.measurable_fun_sum _ fun j _ => (hw i).comp ((measurable_pi_apply j).comp measurable_fst)).div_const _).add
      ((Finset.measurable_fun_sum _ fun j _ => (hw i).comp (measurable_birth _ _ _)).div_const _)
  have hXm : Measurable X := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hVm i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty (fun i ω => recordMean M n ω k (w i)) ω).symm
  have hXn (ω) : 0 ≤ X ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
    (recordMean_nonneg M n ω k (hn _))
  have ht (u : ℝ) (hu : 0 < u) : μ.real {ω | (2*K*a+s*h)+s*u < X ω} ≤ exp (-u) := by
    rcases hB.eq_or_lt with he | hbpos
    · have hz (i : ι) : w i = 0 := funext fun x => le_antisymm ((hb i x).trans_eq he.symm) (hn i x)
      have hs₀ : s = 0 := by simp [s,← he]
      have hX₀ (ω) : X ω = 0 := by simp [X,hz,recordMean,liveMean]
      have hmul : 0 ≤ 2*K*a := by positivity
      simpa [hs₀,hX₀,not_lt.mpr hmul] using exp_nonneg (-u)
    let A (i : ι) := {ω | 2*K*a+s*(h+u) < recordMean M n ω k (w i)}
    have hsub : {ω | (2*K*a+s*h)+s*u < X ω} ⊆ ⋃ i, A i := by
      intro ω hω
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => recordMean M n ω k (w i))
      change X ω = _ at hi
      apply mem_iUnion.mpr
      exact ⟨i,by change _ < recordMean M n ω k (w i); rw [← hi]; simpa [mul_add,add_assoc] using hω⟩
    have hsingle (i : ι) : μ.real (A i) ≤ exp (-(h+u)) := by
      apply (measureReal_mono (μ := μ) ?_).trans (recordMean_exponential_tail M n k hH hk
        (hw i) (hn i) hbpos (hb i) (h+u))
      intro ω hω
      change 2*K*(∫ x, w i x ∂M.prior) + K*B*(h+u)/N < recordMean M n ω k (w i)
      change 2*K*a + s*(h+u) < recordMean M n ω k (w i) at hω
      dsimp only [s] at hω
      rw [div_mul_eq_mul_div] at hω
      have h' := mul_le_mul_of_nonneg_left (ha i) (show 0 ≤ 2*K by positivity)
      linarith
    calc
      _ ≤ μ.real (⋃ i, A i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, exp (-(h+u)) := Finset.sum_le_sum fun i _ => hsingle i
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change L*exp (-(log L+u)) = _
        rw [show -(log L+u) = -u-log L by ring,exp_sub,exp_log (by linarith : 0 < L)]
        field_simp
  obtain ⟨hm,hp'⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hXm hXn
    (show 0 ≤ 2*K*a+s*h by positivity) hs ht
  exact ⟨hm,hp'.trans_eq (by dsimp only [s,N,L,h]; ring)⟩

/-- G4.17, controlled at every moment order by the same physical terminal
majorant that bounds the positive source residual pathwise. -/
theorem lpNorm_sourceRemainderMaximum_le_order {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Model d) (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (w : ι → Point d → ℝ)
    (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i) (hb : ∀ i x, w i x ≤ 2)
    {a : ℝ} (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a) :
    let K := historyConcentrationConstant M H
    let BD := 1+(2*H+1)*2^M.T
    let N := population n
    MemLp (sourceRemainderMaximum M n H w a) p (runLaw M.toSamplerData n) ∧
    lpNorm (sourceRemainderMaximum M n H w a) p (runLaw M.toSamplerData n) ≤
      sqrt N*(2*K*BD*a + 2*K*BD/N*(log (Fintype.card ι)+p)+a) := by
  classical
  intro K BD N
  let μ := runLaw M.toSamplerData n
  let J := ⌈N*H⌉₊
  let W := fun i => sourceRemainderWeight M H (w i)
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean M n ω J (W i))
  have ha' : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hh i := sourceRemainderWeight_properties M hH (hw i) (hn i) (hb i) (ha i)
  obtain ⟨hL,hp'⟩ := recordMean_family_lpNorm_le M n J p hp hH le_rfl W (fun i => (hh i).1)
    (fun i => (hh i).2.1) (fun i => (hh i).2.2.1) (fun i => (hh i).2.2.2)
  have h₁ : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  rw [show sourceRemainderMaximum M n H w a = sqrt N • (X + fun _ => a) from rfl]
  refine ⟨(hL.add (memLp_const a)).const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (lpNorm_add_le hL h₁).trans
  simpa [K,BD,N,abs_of_nonneg ha',Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm,hp.ne'] using
    add_le_add_left hp' a

end NestedSampling
