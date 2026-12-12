module

public import CenteredRecordRecursion
public import BirthSourceMoments
public import SimplexL2

/-! # The short-horizon innovation of the original incoming cloud (G3.45) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling
variable {d : ℕ}

/-- The exact polygon is measurable and bounded by the completed maximum through
the ceiling event. At an integral endpoint only the completed knot is used. -/
theorem incomingInnovation_sup_grid (D : SamplerData d) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let X := supError ε (fun ω t => sqrt (population n)*birthNoiseAt D n f t ω)
    Measurable X ∧ (∀ ω, X ω ≤ birthNoiseMax D n f ⌈population n*ε⌉₊ ω / sqrt (population n)) ∧
      ∀ ω (t : ClockInterval ε), |sqrt (population n)*birthNoiseAt D n f t ω| ≤ X ω := by
  intro X
  let : Nonempty (ClockInterval ε) := ⟨⟨0,le_rfl,hε⟩⟩
  let N := population n
  let J := ⌈N*ε⌉₊
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs : 0 < sqrt N := sqrt_pos.2 hN
  let i (t : ClockInterval ε) : Fin (J+1) := ⟨completed n t,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le)))⟩
  let j (t : ClockInterval ε) : Fin (J+1) := ⟨⌈N*(t:ℝ)⌉₊,Nat.lt_succ_of_le
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))⟩
  let a (t : ClockInterval ε) := N*(t:ℝ)-completed n t
  have ha (t) : a t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1)),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩
  let S (ω : Noise D n) (k : Fin (J+1)) := birthNoiseSum D n f k ω / sqrt N
  have hm : Measurable S := Measurable.of_eval fun k =>
    (((martingale_birthNoiseSum D n f hf ⟨B,hb⟩).stronglyAdapted k).measurable.mono
      ((completedFiltration D n).le _) le_rfl).div_const _
  have he (ω) (t : ClockInterval ε) : sqrt N*birthNoiseAt D n f t ω =
      (1-a t)*S ω (i t) + a t*S ω (j t) := by
    have he' := scaled_birthNoiseAt_sub_completed D n ω t f
    change sqrt N*birthNoiseAt D n f t ω - S ω (i t) = a t * _ / sqrt N at he'
    by_cases h : ⌈N*(t:ℝ)⌉₊ = completed n t
    · have h₀ := Nat.le_ceil (N*(t:ℝ))
      rw [h] at h₀
      have ha₀ : a t = 0 := sub_eq_zero.mpr (h₀.antisymm (Nat.floor_le (mul_nonneg hN.le t.2.1)))
      simpa [ha₀] using sub_eq_zero.mp (by simpa only [ha₀,zero_mul,zero_div] using he')
    · have h₁ := Nat.floor_le_ceil (N*(t:ℝ))
      have h₂ := Nat.ceil_le_floor_add_one (N*(t:ℝ))
      change ⌈N*(t:ℝ)⌉₊ ≠ ⌊N*(t:ℝ)⌋₊ at h
      have hj : (j t).val = completed n t+1 := by
        change ⌈N*(t:ℝ)⌉₊ = ⌊N*(t:ℝ)⌋₊ + 1
        omega
      simp only [S,hj,birthNoiseSum,Finset.sum_range_succ] at he' ⊢
      change _ = (1-a t)*((∑ x ∈ Finset.range (completed n t), birthInnovation D n x f ω)/sqrt N) + _
      linear_combination he'
  have hX : X = fun ω => ⨆ t : ClockInterval ε, |(1-a t)*S ω (i t)+a t*S ω (j t)| := by
    funext ω
    change (⨆ t : ClockInterval ε, |sqrt N*birthNoiseAt D n f t ω|) = _
    simp_rw [he]
  rw [hX]
  have hbound (ω) (k : Fin (J+1)) : |S ω k| ≤ birthNoiseMax D n f J ω/sqrt N := by
    dsimp [S]
    rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (abs_birthNoiseSum_le_max D n f (Nat.le_of_lt_succ k.isLt) ω) hs.le
  have hpoint ω t := abs_convex_grid_le (ha t) (hbound ω (i t)) (hbound ω (j t))
  refine ⟨(measurable_grid_sup i j a ha).comp hm, fun ω => ciSup_le (hpoint ω),?_⟩
  intro ω t
  rw [he]
  exact le_ciSup (f := fun t => |(1-a t)*S ω (i t)+a t*S ω (j t)|)
    ⟨_,forall_mem_range.mpr (hpoint ω)⟩ t

/-- Envelope-only L² estimate for the maximum of the discrete physical birth martingale. -/
theorem incomingInnovation_max_moment (D : SamplerData d) (n J : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    MemLp (birthNoiseMax D n f J) 2 (runLaw D n) ∧
      lpNorm (birthNoiseMax D n f J) 2 (runLaw D n) ^ 2 ≤ 4*(J:ℝ)*B^2 := by
  have hs (k) : MemLp (birthNoiseSum D n f k) 2 (runLaw D n) :=
    memLp_finsetSum _ fun j _ => .of_bound (integrable_birthInnovation D n j f hf ⟨B,hb⟩).aestronglyMeasurable _
      (ae_of_all _ (abs_birthInnovation_le D n j f hb))
  have hM (k) : MemLp (birthNoiseMax D n f k) 2 (runLaw D n) ∧ Measurable (birthNoiseMax D n f k) := by
    induction k with
    | zero => exact ⟨MemLp.zero,measurable_const⟩
    | succ k ih =>
      have hm := ((martingale_birthNoiseSum D n f hf ⟨B,hb⟩).stronglyAdapted (k+1)).measurable.mono
        ((completedFiltration D n).le _) le_rfl
      exact ⟨ih.1.sup (by simpa only [Real.norm_eq_abs] using (hs (k+1)).norm),ih.2.max (continuous_abs.measurable.comp hm)⟩
  refine ⟨(hM J).1,?_⟩
  rw [lpNorm_two_sq_eq_integral_sq _ (hM J).2]
  have ht := integral_birthInnovation_sum_sq_le D n J (fun _ => f) (fun _ => hf) (fun _ => hb)
  change (∫ ω, (birthNoiseSum D n f J ω)^2 ∂runLaw D n) ≤ _ at ht
  linarith [integral_birthNoiseMax_sq_le_terminal D n J hf hb]

/-- The partial first cell scales with its length, including the zero horizon. -/
theorem incomingInnovation_first_cell (D : SamplerData d) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hε₁ : population n*ε < 1) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) :
    let X := supError ε (fun ω t => sqrt (population n)*birthNoiseAt D n f t ω)
    MemLp X 2 (runLaw D n) ∧ lpNorm X 2 (runLaw D n) ≤ sqrt (population n)*ε*B := by
  intro X
  let : Nonempty (ClockInterval ε) := ⟨⟨0,le_rfl,hε⟩⟩
  let N := population n
  let η := birthInnovation D n 0 f
  let μ := runLaw D n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hm : Measurable η := (measurable_birthInnovation_completed D n 0 f hf ⟨B,hb⟩).mono
    ((completedFiltration D n).le _) le_rfl
  have hη : MemLp η 2 μ := .of_bound hm.aestronglyMeasurable _ (ae_of_all _ (abs_birthInnovation_le D n 0 f hb))
  have hηnorm : lpNorm η 2 μ ≤ B := by
    apply (sq_le_sq₀ lpNorm_nonneg hB).mp
    rw [lpNorm_two_sq_eq_integral_sq _ hm]
    simpa [η,μ] using integral_birthInnovation_sum_sq_le D n 1 (fun _ => f) (fun _ => hf) (fun _ => hb)
  have hmX := (incomingInnovation_sup_grid D n hε hf hb).1
  let Y := (sqrt N*ε) • (fun ω => ‖η ω‖)
  have hY : MemLp Y 2 μ := hη.norm.const_smul _
  have hXY (ω) : ‖X ω‖ ≤ Y ω := by
    have hnorm : ‖X ω‖ = X ω := Real.norm_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)
    rw [hnorm]
    apply ciSup_le
    intro t
    have htN : N*(t:ℝ) < 1 := (mul_le_mul_of_nonneg_left t.2.2 hN.le).trans_lt hε₁
    have hk : completed n t = 0 := Nat.floor_eq_zero.mpr htN
    change |sqrt N*((birthNoiseSum D n f (completed n t) ω+(N*(t:ℝ)-completed n t)*_)/N)| ≤ _
    rw [hk]
    simp only [birthNoiseSum,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,sub_zero,zero_add]
    rw [show N*(t:ℝ)*birthInnovation D n 0 f ω/N = t*η ω by dsimp [η]; field_simp]
    change _ ≤ (sqrt N*ε)*‖η ω‖
    rw [abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg t.2.1,Real.norm_eq_abs]
    rw [← mul_assoc]
    gcongr
    exact t.2.2
  refine ⟨hY.mono' hmX.aestronglyMeasurable (ae_of_all _ hXY),(lpNorm_mono_real hY hXY).trans ?_⟩
  rw [show Y = (sqrt N*ε) • (fun ω => ‖η ω‖) from rfl,lpNorm_const_smul,lpNorm_norm hm.aestronglyMeasurable]
  simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hε)] using
    mul_le_mul_of_nonneg_left hηnorm (mul_nonneg (sqrt_nonneg N) hε)

/-- G3.45's innovation term, with the same constant for all rows and for the
polygon on every horizon ε ≥ 0, before or after the first completed event. -/
theorem incomingInnovation_sup_moment (D : SamplerData d) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let X := supError ε (fun ω t => sqrt (population n)*birthNoiseAt D n f t ω)
    MemLp X 2 (runLaw D n) ∧ lpNorm X 2 (runLaw D n) ≤ sqrt (8*ε)*B := by
  intro X
  let N := population n
  let μ := runLaw D n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs : 0 < sqrt N := sqrt_pos.2 hN
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  by_cases h : N*ε < 1
  · obtain ⟨hi,hX⟩ := incomingInnovation_first_cell D n hε h hf hb
    refine ⟨hi,hX.trans (mul_le_mul_of_nonneg_right ?_ hB)⟩
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,sq_sqrt hN.le]
    nlinarith only [mul_le_mul_of_nonneg_right h.le hε,hε]
  let J := ⌈N*ε⌉₊
  have hJ : (J:ℝ) ≤ 2*N*ε := by
    have he := Nat.ceil_lt_add_one (mul_nonneg hN.le hε)
    change (J:ℝ) < N*ε+1 at he
    linarith
  obtain ⟨hm,hmax,_⟩ := incomingInnovation_sup_grid D n hε hf hb
  obtain ⟨hU,hUnorm⟩ := incomingInnovation_max_moment D n J hf hb
  let V := (sqrt N)⁻¹ • birthNoiseMax D n f J
  have hV : MemLp V 2 μ := hU.const_smul _
  have hXV (ω) : ‖X ω‖ ≤ V ω := by
    have hnorm : ‖X ω‖ = X ω := Real.norm_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)
    rw [hnorm]
    simpa only [V,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul] using hmax ω
  refine ⟨hV.mono' hm.aestronglyMeasurable (ae_of_all _ hXV),(lpNorm_mono_real hV hXV).trans ?_⟩
  rw [show V = (sqrt N)⁻¹ • birthNoiseMax D n f J from rfl,lpNorm_const_smul,coe_nnnorm,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← div_eq_inv_mul,div_le_iff₀ hs]
  apply (sq_le_sq₀ lpNorm_nonneg (by positivity)).mp
  rw [mul_pow,mul_pow,sq_sqrt hN.le,sq_sqrt (by positivity)]
  nlinarith only [hUnorm,mul_le_mul_of_nonneg_right hJ (sq_nonneg B)]

end NestedSampling
