module

public import SimplexL2
public import SourceConcentration
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Second moments of finite maxima from the Bernstein source tail (G3.14) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling

/-- A unit exponential upper tail bounds the first and second moments by 1 and 2. -/
theorem exponential_excess_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q : Ω → ℝ} (hQ : MemLp Q 2 μ) (hn : ∀ ω, 0 ≤ Q ω)
    (htail : ∀ u, 0 < u → μ.real {ω | u < Q ω} ≤ exp (-u)) :
    (∫ ω, Q ω ∂μ) ≤ 1 ∧ (∫ ω, (Q ω)^2 ∂μ) ≤ 2 := by
  have hOne := integral_exp_neg_rpow (p := 1) zero_lt_one
  have hHalf := integral_exp_neg_rpow (p := 1/2) (by norm_num)
  have he₁ : (∫ x : ℝ in Ioi 0, exp (-x)) = 1 := by
    simpa only [rpow_one, div_one] using hOne.trans (by
      norm_num [Real.Gamma_add_one])
  have he₂ : (∫ x : ℝ in Ioi 0, exp (-(sqrt x))) = 2 := by
    rw [show 1 / (1/2:ℝ) + 1 = ((2:ℕ):ℝ)+1 by norm_num, Real.Gamma_nat_eq_factorial] at hHalf
    simpa only [sqrt_eq_rpow, Nat.factorial_two, Nat.cast_ofNat] using hHalf
  have hi₁ : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [he₁]; norm_num)
  have hi₂ : IntegrableOn (fun x : ℝ => exp (-(sqrt x))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [he₂]; norm_num)
  constructor
  · rw [(hQ.integrable (by norm_num)).integral_eq_integral_meas_lt (ae_of_all _ hn), ← he₁]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hi₁
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx using htail x hx
  · rw [hQ.integrable_sq.integral_eq_integral_meas_lt (ae_of_all _ fun ω => sq_nonneg _), ← he₂]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hi₂
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have h := htail (sqrt x) (sqrt_pos.mpr hx)
    apply (measureReal_mono (μ := μ) (s₂ := {ω | sqrt x < Q ω}) ?_).trans h
    intro ω hω
    exact (sqrt_lt hx.le (hn ω)).mpr hω

/-- A nonnegative bounded variable whose tail at a*(h+x)^{1/2}+b*(h+x) is
at most exp(-x) has the G3.14 second moment, with the two distinct offsets. -/
private theorem lpNorm_two_of_bernstein_excess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ ω, 0 ≤ X ω)
    {C : ℝ} (hC : ∀ ω, X ω ≤ C) {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hh : 0 ≤ h)
    (ht : ∀ u, 0 < u → μ.real {ω | a*sqrt (h+u) + b*(h+u) < X ω} ≤ exp (-u)) :
    lpNorm X 2 μ ≤ a*sqrt (h+1) + b*(h+2) := by
  let R (ω : Ω) := (sqrt (a^2+4*b*X ω)-a)/(2*b)
  let T (ω : Ω) := (R ω)^2
  let Q (ω : Ω) := max (T ω - h) 0
  have hRm : Measurable R := by dsimp [R]; fun_prop
  have hTm : Measurable T := hRm.pow_const 2
  have hQm : Measurable Q := (hTm.sub measurable_const).max measurable_const
  have hRn (ω) : 0 ≤ R ω := by
    apply div_nonneg _ (by positivity)
    have hle : a^2 ≤ a^2+4*b*X ω := le_add_of_nonneg_right (by positivity [hn ω])
    simpa only [sqrt_sq ha] using sub_nonneg.mpr (sqrt_le_sqrt hle)
  have hTn (ω) : 0 ≤ T ω := sq_nonneg _
  have hQn (ω) : 0 ≤ Q ω := le_max_right _ _
  have hId (ω) : X ω = a*R ω + b*T ω := by
    have hx := Real.sq_sqrt (show 0 ≤ a^2+4*b*X ω by have := hn ω; positivity)
    dsimp [T,R]
    field_simp
    ring_nf at hx ⊢
    linarith only [hx]
  have hTb (ω) : T ω ≤ C/b := by
    apply (le_div_iff₀ hb).mpr
    linarith only [hC ω, hId ω, mul_nonneg ha (hRn ω)]
  have hQb (ω) : |Q ω| ≤ C/b := by
    rw [abs_of_nonneg (hQn ω)]
    exact max_le ((sub_le_self _ hh).trans (hTb ω)) ((hTn ω).trans (hTb ω))
  have hQL : MemLp Q 2 μ := .of_bound hQm.aestronglyMeasurable _ (ae_of_all _ hQb)
  have hQt (u) (hu : 0 < u) : μ.real {ω | u < Q ω} ≤ exp (-u) := by
    apply (measureReal_mono (μ := μ) (s₂ := {ω | a*sqrt (h+u)+b*(h+u) < X ω}) ?_).trans (ht u hu)
    intro ω hω
    have htu : h+u < T ω := by
      have hlt : u < max (T ω - h) 0 := hω
      rcases lt_max_iff.mp hlt with hh' | hh'
      · linarith
      · linarith
    have hru : sqrt (h+u) ≤ R ω := (sqrt_le_iff).mpr ⟨hRn ω, htu.le⟩
    change a*_+b*_ < _
    rw [hId ω]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hru ha) (mul_lt_mul_of_pos_left htu hb)
  obtain ⟨hm₁,hm₂⟩ := exponential_excess_moments hQL hQn hQt
  have hTQ (ω) : T ω ≤ h + Q ω := by linarith only [le_max_left (T ω - h) 0]
  have hTL : MemLp T 2 μ := .of_bound hTm.aestronglyMeasurable _ (ae_of_all _ fun ω =>
    (abs_of_nonneg (hTn ω)).le.trans (hTb ω))
  have hRL : MemLp R 2 μ := (memLp_two_iff_integrable_sq hRm.aestronglyMeasurable).mpr
    (hTL.integrable (by norm_num))
  have hTint : (∫ ω, T ω ∂μ) ≤ h+1 := calc
    _ ≤ ∫ ω, h+Q ω ∂μ := integral_mono (hTL.integrable (by norm_num))
      ((integrable_const _).add (hQL.integrable (by norm_num))) hTQ
    _ ≤ _ := by rw [integral_add (integrable_const _) (hQL.integrable (by norm_num))]; simpa using hm₁
  have hR2 : lpNorm R 2 μ ≤ sqrt (h+1) := by
    apply (le_sqrt (lpNorm_nonneg) (by linarith)).mpr
    rw [lpNorm_two_sq_eq_integral_sq μ hRm]
    exact hTint
  have hQ2 : lpNorm Q 2 μ ≤ 2 := by
    rw [← lpNorm_two_sq_eq_integral_sq μ hQm] at hm₂
    nlinarith [lpNorm_nonneg (f := Q) (p := 2) (μ := μ)]
  have hT2 : lpNorm T 2 μ ≤ h+2 := calc
    _ ≤ lpNorm ((fun _ : Ω => h) + Q) 2 μ := lpNorm_mono_real ((memLp_const _).add hQL)
      (fun ω => (abs_of_nonneg (hTn ω)).le.trans (hTQ ω))
    _ ≤ _ := (lpNorm_add_le' hQL (by norm_num)).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hh] using hQ2)
  have hfun : X = a • R + b • T := funext hId
  rw [hfun]
  calc
    _ ≤ lpNorm (a • R) 2 μ + lpNorm (b • T) 2 μ := lpNorm_add_le (hRL.const_smul a) (by norm_num)
    _ ≤ _ := by
      simp only [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb.le]
      exact add_le_add (mul_le_mul_of_nonneg_left hR2 ha) (mul_le_mul_of_nonneg_left hT2 hb.le)

/-- G3.14 from the one-coordinate tail on the same row. No independence across
the finite family is required. -/
theorem lpNorm_family_max_bernstein {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hn : ∀ i ω, 0 ≤ X i ω) (hbnd : ∀ i, ∃ C : ℝ, ∀ ω, X i ω ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : ∀ i x, 0 ≤ x → μ.real {ω | a*sqrt x + b*x < X i ω} ≤ exp (-x)*3) :
    let h := log (3*(Fintype.card ι : ℝ))
    let Y (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    MemLp Y 2 μ ∧ lpNorm Y 2 μ ≤ a*sqrt (h+1) + b*(h+2) := by
  classical
  intro h Y
  have hcard : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hh : 0 ≤ h := log_nonneg (by linarith)
  have hY : Measurable Y := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty X ω).symm
  have hYn (ω) : 0 ≤ Y ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
    (hn _ ω)
  choose C hC using hbnd
  have hYb (ω) : Y ω ≤ Finset.univ.sup' Finset.univ_nonempty C := by
    apply Finset.sup'_le
    intro i _
    exact (hC i ω).trans (Finset.le_sup' _ (Finset.mem_univ i))
  refine ⟨.of_bound hY.aestronglyMeasurable _ (ae_of_all _ fun ω => (abs_of_nonneg (hYn ω)).le.trans (hYb ω)), ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let b' := b+ε/(h+2)
  have hb' : 0 < b' := add_pos_of_nonneg_of_pos hb (div_pos hε (by linarith))
  have hs (u) (hu : 0 < u) : μ.real {ω | a*sqrt (h+u)+b'*(h+u) < Y ω} ≤ exp (-u) := by
    let x := h+u
    let A (i : ι) := {ω | a*sqrt x+b*x < X i ω}
    have hx : 0 ≤ x := add_nonneg hh hu.le
    have hsub : {ω | a*sqrt (h+u)+b'*(h+u) < Y ω} ⊆ ⋃ i, A i := by
      intro ω hω
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => X i ω)
      change _ < Y ω at hω
      change Y ω = _ at hi
      apply Set.mem_iUnion.mpr
      refine ⟨i,?_⟩
      change a*sqrt x+b*x < X i ω
      rw [← hi]
      exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg hε.le (by linarith : 0 ≤ h+2))) hx) _) hω
    calc
      _ ≤ μ.real (⋃ i, A i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, exp (-x)*3 := Finset.sum_le_sum fun i _ => ht i x hx
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [show -x = -u - h by unfold x; ring, exp_sub, exp_log (by linarith : 0 < 3*(Fintype.card ι:ℝ))]
        field_simp
  have hbound := lpNorm_two_of_bernstein_excess (μ := μ) hY hYn hYb ha hb' hh hs
  refine hbound.trans_eq ?_
  dsimp [b']
  field_simp [(by linarith : h+2 ≠ 0)]
  ring

/-- G3.14 for the supremum of the interpolated initial-plus-birth source on the
actual row law, jointly over any nonempty finite family of bounded Borel tests. -/
theorem interpolatedSource_family_max (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    {B σ : ℝ} (hb : ∀ i z, |f i z| ≤ B) (hσ : ∀ i, sqrt (∫ z, (f i z)^2 ∂M.prior) ≤ σ) :
    let h := log (3*(Fintype.card ι : ℝ))
    let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty
      (fun i => supError H (interpolatedSource M.toSamplerData n (f i)) ω)
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤
      sourceConcentrationConstant M H * (σ * sqrt (h+1) + B*(h+2)/sqrt (population n)) := by
  let κ := sourceConcentrationConstant M H
  let S i := supError H (interpolatedSource M.toSamplerData n (f i))
  let μ := runLaw M.toSamplerData n
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb (Classical.arbitrary ι) 0)
  have hσ₀ : 0 ≤ σ := (sqrt_nonneg _).trans (hσ (Classical.arbitrary ι))
  have hκ : 0 ≤ κ := sourceConcentrationConstant_nonneg M hH
  have hS (i) : Measurable (S i) := measurable_interpolatedSource_sup _ n hH (hf i) (hb i)
  have hSn (i) (ω) : 0 ≤ S i ω := Real.iSup_nonneg fun _ => abs_nonneg _
  have hSb (i) : ∃ C : ℝ, ∀ ω, S i ω ≤ C := by
    obtain ⟨C,hC⟩ := bounded_interpolatedSource_sup M.toSamplerData n hH (hf i) (hb i)
    exact ⟨C,fun ω => (le_abs_self _).trans (hC ω)⟩
  have ht (i) (x : ℝ) (hx : 0 ≤ x) :
      μ.real {ω | (κ*σ) * sqrt x + (κ*B / sqrt (population n))*x < S i ω} ≤ exp (-x)*3 := by
    apply (measureReal_mono (μ := μ) ?_).trans (interpolatedSource_tail M n hH (hf i) (hb i) hx)
    intro ω hω
    change κ * (sqrt (∫ z, (f i z)^2 ∂M.prior) * sqrt x + B*x/sqrt (population n)) < S i ω
    change κ*σ*sqrt x+(κ*B/sqrt (population n))*x < S i ω at hω
    apply lt_of_le_of_lt _ hω
    calc
      _ ≤ κ * (σ * sqrt x + B*x/sqrt (population n)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right (hσ i) (sqrt_nonneg _)) _) hκ
      _ = _ := by ring
  obtain ⟨hi,hle⟩ := lpNorm_family_max_bernstein S hS hSn hSb (mul_nonneg hκ hσ₀)
    (div_nonneg (mul_nonneg hκ hB) (sqrt_nonneg _)) ht
  exact ⟨hi, hle.trans_eq (by dsimp only [κ]; ring)⟩

end NestedSampling
