module

public import WordRecordMoment
public import WordOrbitDrift
public import WordSourceChaining
public import IntegratedResidualLimit

/-! # The bounded Borel coordinate estimate on actual rows (G3.42, G2T.56) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

/-- The G3.43 bound before factoring out the quadratic dependence on depth. -/
def wordRecordMomentBound (M : Model d) (H : ℝ) (m k : ℕ) : ℝ :=
  let a := wordOrbitDriftCoefficient H * H
  Real.exp a * ((fullWordEntropyConstant M m * wordSourceChainConstant M H) *
    (((k:ℝ)+1)^2+2*((k:ℝ)+1)*a+a^2+a)+
    H * (historicalBinMomentBound M H 2 + 3/Real.sqrt 2))

/-- The supremum covers all real parameters and the entire original row polygon.
The leaves may be arbitrary deterministic Borel tests in the unit envelope. -/
theorem wordOrbitRecord_uniform [NeZero m] (M : Model d) {F : Fin m → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hb : ∀ i x, |F i x| ≤ 1)
    (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1) (k n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F k n ω t
    MemLp X 2 (runLaw M.toSamplerData n) ∧
      lpNorm X 2 (runLaw M.toSamplerData n) ≤ wordRecordMomentBound M H m k := by
  have bpos : 0 ≤ wordOrbitDriftCoefficient H := by unfold wordOrbitDriftCoefficient; positivity
  have Bpos := mul_nonneg ((zero_le_one.trans (one_le_fullWordEntropyConstant M m)))
    (wordSourceChainConstant_nonneg M hH)
  obtain ⟨hm,he⟩ := wordOrbitDriftError_moments_bins M n 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he
  exact wordOrbitRecord_moment_of_recursion M hF hb n hH bpos Bpos (lpNorm_nonneg.trans he)
    _ hm he (wordOrbitDriftError_nonneg M n hH) (fun j => wordOrbitSource_uniform M hF hb j n hH)
    (fun j ω _ ht => intervalIntegrable_wordOrbitRecord M hF hb j n ω ht.1)
    (fun j ω _ ht => wordOrbitRecord_drift_recursion M hF hb i₁ h₁ j n ω ht) k

theorem centeredRecord_mul (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (c : ℝ) :
    centeredRecord M n ω t (fun x => c*f x) = c*centeredRecord M n ω t f := by
  have hc x : |c*f x| ≤ |c| * B := (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))
  simp only [centeredRecord,← integral_fluidRecordLaw,
    ← integral_recordMeasureAt_bounded M n ω ht hf hb,
    ← integral_recordMeasureAt_bounded M n ω ht (hf.const_mul c) hc,integral_const_mul]
  ring

theorem measurable_centeredRecord_unit_sup (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Measurable (supError H (fun ω t => centeredRecord M n ω t f)) := by
  let F := fun _ : Fin 1 => f
  have eqv (ω : Noise M.toSamplerData n) (t : ClockInterval H) :
      wordOrbitRecord M F 0 n ω t = |centeredRecord M n ω t f| := by
    apply le_antisymm
    · apply ciSup_le
      rintro ⟨i,w,hw⟩
      have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      simp [wordOrbitTest,he,wordTest,F]
    · exact le_wordOrbitRecord M (fun _ => hf) (fun _ => hb) ω t.2.1
        (⟨0,[],le_rfl⟩ : WordOrbitIndex 1 0)
  have Hm := measurable_wordOrbitRecord_time_sup M (F := F) (fun _ => hf) (fun _ => hb) 0 n hH
  change Measurable fun ω => ⨆ t : ClockInterval H, |centeredRecord M n ω t f|
  simpa only [eqv] using Hm

private theorem centeredRecord_unit_sup_bound (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    let X := supError H (fun ω t => centeredRecord M n ω t f)
    MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ wordRecordMomentBound M H 2 0 := by
  intro X
  let F := fun i : Fin 2 => if i=0 then (fun _ : Point d => (1:ℝ)) else f
  have hF (i : Fin 2) : Measurable (F i) := by by_cases h : i=0 <;> simp [F,h,hf]
  have bF (i : Fin 2) (x) : |F i x| ≤ 1 := by by_cases h : i=0 <;> simp [F,h,hb]
  obtain ⟨hm,hL⟩ := wordOrbitRecord_uniform M hF bF 0 (by simp [F]) 0 n hH
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hdom (ω : Noise M.toSamplerData n) :
      ‖X ω‖ ≤ ⨆ t : ClockInterval H, wordOrbitRecord M F 0 n ω t := by
    change ‖⨆ t : ClockInterval H, |centeredRecord M n ω t f|‖ ≤ _
    rw [Real.norm_of_nonneg (Real.iSup_nonneg (f := fun t : ClockInterval H => |centeredRecord M n ω t f|) fun _ => abs_nonneg _)]
    apply ciSup_le
    intro t
    have hz := le_wordOrbitRecord M hF bF ω t.2.1 (⟨1,[],le_rfl⟩ : WordOrbitIndex 2 0)
    have hval : F 1 = f := by simp [F]
    apply (show |centeredRecord M n ω t f| ≤ wordOrbitRecord M F 0 n ω t by
      simpa only [wordOrbitTest,wordTest,hval] using hz).trans
    exact le_ciSup (f := fun t : ClockInterval H => wordOrbitRecord M F 0 n ω t)
      ⟨_,forall_mem_range.mpr fun t => (wordOrbitRecord_bounds M hF bF 0 n ω t.2).2⟩ t
  exact ⟨hm.mono' (measurable_centeredRecord_unit_sup M n hH hf hb).aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hm hdom).trans hL⟩

/-- G3.42 under each physical row law, with one constant for all deterministic
bounded Borel coordinates. The time supremum includes the fractional terminal birth. -/
theorem centeredRecord_sup_moment (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {g : Point d → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    let X := supError H (fun ω t => centeredRecord M n ω t g)
    MemLp X 2 (runLaw M.toSamplerData n) ∧
      lpNorm X 2 (runLaw M.toSamplerData n) ≤ wordRecordMomentBound M H 2 0 * C := by
  intro X
  have hc := (abs_nonneg _).trans (hb 0)
  let f := fun x => g x/C
  have hf : Measurable f := hg.div_const C
  have bf (x) : |f x| ≤ 1 := by
    rcases hc.eq_or_lt with rfl | hc
    · simp [f]
    · simp [f,abs_div,abs_of_pos hc,(div_le_one hc).2 (hb x)]
  have he (x) : C*f x = g x := by
    rcases hc.eq_or_lt with rfl | hc
    · simpa using (abs_nonpos_iff.mp (hb x)).symm
    · dsimp [f]; field_simp
  let Y := supError H (fun ω t => centeredRecord M n ω t f)
  have hXY : X = C • Y := by
    funext ω
    change (⨆ t : ClockInterval H, |centeredRecord M n ω t g|) = C*(⨆ t : ClockInterval H, |centeredRecord M n ω t f|)
    rw [Real.mul_iSup_of_nonneg hc]
    apply iSup_congr
    intro t
    have h := centeredRecord_mul M n ω t.2.1 hf bf C
    simp_rw [he] at h
    rw [h,abs_mul,abs_of_nonneg hc]
  obtain ⟨hmem,hbound⟩ := centeredRecord_unit_sup_bound M n hH hf bf
  rw [hXY]
  refine ⟨hmem.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_left hbound hc

/-- The previously open G2T.56 hypothesis. The physical row law and deterministic
fluid centre are exactly those in the finite-time comparison. -/
theorem recordCoordinateBound_of_model (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    RecordCoordinateBound M H (wordRecordMomentBound M H 2 0) := by
  intro n t ht g hg C hb
  obtain ⟨hm,hL⟩ := centeredRecord_sup_moment M n hH hg hb
  apply (lpNorm_mono_real hm (fun ω => ?_)).trans hL
  have hcap (v : ClockInterval H) : |centeredRecord M n ω v g| ≤ 2 * Real.sqrt (population n) * (1+H) * C := by
    apply (abs_centeredRecord_le M n ω v.property.1 hg hb).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right v.property.2 1) (by positivity))
      ((abs_nonneg _).trans (hb 0))
  exact le_ciSup (f := fun v : ClockInterval H => |centeredRecord M n ω v g|)
    ⟨_,forall_mem_range.mpr hcap⟩ (⟨t,ht⟩ : ClockInterval H)

theorem wordRecordMomentBound_nonneg (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    0 ≤ wordRecordMomentBound M H 2 0 := by
  have h := (centeredRecord_sup_moment M 0 hH (g := fun _ => (1:ℝ)) measurable_const
    (C := 1) (fun _ => le_of_eq abs_one)).2
  simpa using lpNorm_nonneg.trans h

/-- G2T.59 on each actual row now requires only the two target-specific residual limits. -/
theorem recordComparisonError_tendsto_of_residualLimits (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hres : RecordResidualLimits M t f) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t f) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_residuals M (wordRecordMomentBound_nonneg M (ht.1.trans ht.2))
    (recordCoordinateBound_of_model M (ht.1.trans ht.2)) ht hf hb hres

/-- Finite-dimensional Gaussian transfer to the actual centred record given G2T.57
for each specified pair of terminal time and test. -/
theorem centeredRecord_vector_clt_of_residualLimits (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (hres : ∀ i, RecordResidualLimits M (t i) (f i)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (f i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) :=
  centeredRecord_vector_clt_of_residuals M hH (wordRecordMomentBound_nonneg M hH)
    (recordCoordinateBound_of_model M hH) t f hf bf hres

end NestedSampling
