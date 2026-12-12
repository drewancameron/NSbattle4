module

public import RecordCutFiniteCLT
public import GeneralDrivingVector
import InitialObservationCLT

/-! # Joint finite-dimensional identification for G4.68

All coordinates are taken on the same physical run. Initialization and interpolated
innovation may use any bounded Borel test, independently of the record leaf family.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
namespace NestedSampling
variable {d l p : ℕ}

inductive RecordSourceKind where
  | record
  | initial
  | innovation
  deriving DecidableEq

/-- Initialization is held constant as the clock varies. -/
def recordSourceValue (M : Model d) (k : RecordSourceKind) (t : ℝ) (f : Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match k with
  | .record => centeredRecord M n ω t f
  | .initial => Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior)
  | .innovation => Real.sqrt (population n) * birthNoiseAt M.toSamplerData n f t ω

def recordSourceInitial (M : Model d) (k : RecordSourceKind) (t : ℝ) (f : Point d → ℝ) :
    Point d → ℝ :=
  match k with
  | .record => backward M 0 t f
  | .initial => f
  | .innovation => fun _ => 0

/-- The sum and covariance truncate each curve at its own terminal time. -/
def recordSourceCurve (M : Model d) (k : RecordSourceKind) (t : ℝ) (f : Point d → ℝ) :
    ℝ → Point d → ℝ :=
  match k with
  | .record => fun s => backward M s t f
  | .initial => fun _ _ => 0
  | .innovation => fun _ => f

theorem recordSource_regular (M : Model d) {H : ℝ} (k : RecordSourceKind) (t : ClockInterval H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    let g := recordSourceInitial M k t f
    let U := recordSourceCurve M k t f
    Measurable g ∧ (∃ B : ℝ, ∀ x, |g x| ≤ B) ∧
      (∀ s ∈ Icc 0 H, Measurable (U s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) ∧ UniformTimeTest H U := by
  cases k with
  | record =>
    obtain ⟨z,hz⟩ := M.minimum_zero
    obtain ⟨hm,⟨B,hb⟩,hu⟩ := backward_testCurve_on_horizon M hz
      (fun a g _ _ => M.tau_eq_massAngularTrace hz a g) t f hf bf
    have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,t.2.1.trans t.2.2⟩
    exact ⟨hm 0 h0,⟨B,hb 0 h0⟩,hm,⟨B,hb⟩,hu⟩
  | initial =>
    exact ⟨hf,bf,fun _ _ => measurable_const,⟨0,fun _ _ _ => by simp [recordSourceCurve]⟩,
      uniformTimeTest_of_lipschitz (K := 0) le_rfl (by simp [recordSourceCurve])⟩
  | innovation =>
    obtain ⟨B,hb⟩ := bf
    exact ⟨measurable_const,⟨0,fun _ => by simp [recordSourceInitial]⟩,
      fun _ _ => hf,⟨B,fun _ _ => hb⟩,
      uniformTimeTest_of_lipschitz (K := 0) le_rfl (by simp [recordSourceCurve])⟩

theorem measurable_recordSourceValue (M : Model d) (k : RecordSourceKind) (t : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (n : ℕ) :
    Measurable (recordSourceValue M k t f n) := by
  cases k with
  | record =>
    exact measurable_centeredRecord_param M n measurable_id measurable_const
      (f := fun _ => f) (hf.comp measurable_snd)
  | initial =>
    exact ((measurable_liveMean M.toSamplerData n 0 hf).sub_const (∫ x, f x ∂M.prior)).const_mul
      (Real.sqrt (population n))
  | innovation =>
    let D := M.toSamplerData
    have hm (j : ℕ) : Measurable (birthInnovation D n j f) :=
      (measurable_birthInnovation_completed D n j f hf bf).mono ((completedFiltration D n).le _) le_rfl
    have hs : Measurable (birthNoiseSum D n f (completed n t)) :=
      Finset.measurable_sum _ (fun j _ => hm j)
    have hW : Measurable (birthNoiseAt D n f t) :=
      (hs.add ((hm (completed n t)).const_mul (population n*t-completed n t))).div_const (population n)
    exact hW.const_mul (Real.sqrt (population n))

/-- G4.65 for records, exact equality for initial tests and the deterministic
G3.47 partial-cell error for innovations. -/
theorem recordSource_comparison_L2 (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {H : ℝ} (k : RecordSourceKind) (t : ClockInterval H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hspan : k = .record → f ∈ physicalWordSpan M F)
    (hm : ∀ n, Measurable (generalDrivingNoise M t (recordSourceInitial M k t f)
      (recordSourceCurve M k t f) n)) :
    let E (n : ℕ) (ω : Noise M.toSamplerData n) := recordSourceValue M k t f n ω -
      generalDrivingNoise M t (recordSourceInitial M k t f) (recordSourceCurve M k t f) n ω
    (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  cases k with
  | record => exact recordComparisonError_L2_of_mem_physicalWordSpan M t.2 hF bF i₁ h₁ (hspan rfl)
  | initial =>
    simp [recordSourceValue,recordSourceInitial,recordSourceCurve,generalDrivingNoise,
      birthInnovation,survivorBirthMean,walkTest]
  | innovation =>
    intro E
    have hE n : Measurable (E n) := (measurable_recordSourceValue M .innovation t f hf bf n).sub (hm n)
    obtain ⟨B,hb⟩ := bf
    let b (n : ℕ) := 2*B/Real.sqrt (population n)
    have hbound (n) (ω) : |E n ω| ≤ b n := by
      simpa only [E,b,recordSourceValue,recordSourceInitial,recordSourceCurve,generalDrivingNoise,
        liveMean,Finset.sum_const_zero,zero_div,integral_zero,sub_zero,mul_zero,zero_add,birthNoiseSum]
        using abs_scaled_birthNoiseAt_sub_completed_le M.toSamplerData n ω t.2.1 hb
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have hlim : Tendsto b atTop (𝓝 0) :=
      Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN) _
    refine ⟨fun n => MemLp.of_bound (hE n).aestronglyMeasurable (b n) (ae_of_all _ (hbound n)),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => lpNorm_nonneg) (fun n => ?_)⟩
    have hB := (abs_nonneg _).trans (hb 0)
    have hb0 : 0 ≤ b n := by dsimp [b]; positivity
    exact (lpNorm_mono_real (memLp_const (b n)) (hbound n)).trans_eq
      (by simp [Real.norm_eq_abs,abs_of_nonneg hb0])

/-- The Euclidean row perturbation criterion with coordinatewise square errors. -/
theorem vector_clt_of_row_L2 {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure Q]
    {x y : (n : ℕ) → Ω n → Fin p → ℝ}
    (hX : TendstoInDistribution (fun n ω => WithLp.toLp 2 (x n ω)) atTop id P Q)
    (hx : ∀ n i, Measurable (fun ω => x n ω i))
    (hy : ∀ n i, Measurable (fun ω => y n ω i))
    (hc : ∀ i, (∀ n, MemLp (fun ω => y n ω i - x n ω i) 2 (P n)) ∧
      Tendsto (fun n => lpNorm (fun ω => y n ω i - x n ω i) 2 (P n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (y n ω)) atTop id P Q := by
  let X (n : ℕ) (ω : Ω n) := WithLp.toLp 2 (x n ω)
  let Y (n : ℕ) (ω : Ω n) := WithLp.toLp 2 (y n ω)
  let E (n : ℕ) (i : Fin p) (ω : Ω n) := y n ω i - x n ω i
  have he (n i) : Measurable (E n i) := (hy n i).sub (hx n i)
  have hI (n i) : Integrable (fun ω => (E n i ω)^2) (P n) := ((hc i).1 n).integrable_sq
  let R (n : ℕ) (ω : Ω n) := ‖Y n ω - X n ω‖^2
  have hR (n : ℕ) (ω : Ω n) : R n ω = ∑ i, (E n i ω)^2 := by
    simp only [R,EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    rfl
  have hRI (n) : Integrable (R n) (P n) := by
    simp only [funext (hR n)]
    exact integrable_finsetSum _ fun i _ => hI n i
  have hlim : Tendsto (fun n => ∫ ω, R n ω ∂P n) atTop (𝓝 0) := by
    have hsum (n) : (∫ ω, R n ω ∂P n) = ∑ i, lpNorm (E n i) 2 (P n) ^ 2 := by
      simp only [hR,integral_finsetSum _ (fun i _ => hI n i),lpNorm_two_sq_eq_integral_sq _ (he _ _)]
    simpa only [hsum,zero_pow (by omega : 2 ≠ 0),Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => (hc i).2.pow 2))
  apply tendstoInDistribution_of_row_perturbation (X := X) (Y := Y)
    hX
    (fun n => (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hy n)))
    (fun n => (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hx n)))
  intro ε hε
  have hlim' : Tendsto (fun n => (∫ ω, R n ω ∂P n) / ε^2) atTop (𝓝 0) :=
    by simpa using hlim.div_const (ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim') (fun _ => bot_le)
  intro n
  let μ := P n
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => sq_nonneg ‖Y n ω-X n ω‖)
    (hRI n) (ε^2)
  have hset : {ω | ε ≤ ‖Y n ω - X n ω‖} = {ω | ε^2 ≤ ‖Y n ω-X n ω‖^2} := by
    ext ω
    exact (sq_le_sq₀ hε.le (norm_nonneg _)).symm
  change μ {ω | ε ≤ ‖Y n ω - X n ω‖} ≤ ENNReal.ofReal ((∫ ω, R n ω ∂μ)/ε^2)
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  simpa only [mul_comm,measureReal_def] using hm

/-- G2T.37–39 covariance on one mixed list, including cross-covariances. -/
def recordSourceCovMatrix (M : Model d) {H : ℝ} (k : Fin p → RecordSourceKind)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  generalDrivingCovMatrix M t (fun i => recordSourceInitial M (k i) (t i) (f i))
    (fun i => recordSourceCurve M (k i) (t i) (f i))

theorem recordSourceCovMatrix_posSemidef (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (k : Fin p → RecordSourceKind) (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (recordSourceCovMatrix M k t f).PosSemidef := by
  have h i := recordSource_regular M (k i) (t i) (f i) (hf i) (bf i)
  exact generalDrivingCovMatrix_posSemidef M hH t _ _
    (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2)

/-- G4.68 finite projections with arbitrary deterministic initialization and
interpolated innovation coordinates appended to the word-span records. -/
theorem recordSourceValue_vector_clt (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {H : ℝ} (hH : 0 ≤ H) (k : Fin p → RecordSourceKind)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (hspan : ∀ i, k i = .record → f i ∈ physicalWordSpan M F) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      recordSourceValue M (k i) (t i) (f i) n ω)) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (recordSourceCovMatrix M k t f)) := by
  let g i := recordSourceInitial M (k i) (t i) (f i)
  let U i := recordSourceCurve M (k i) (t i) (f i)
  have h i := recordSource_regular M (k i) (t i) (f i) (hf i) (bf i)
  have hx n i := measurable_generalDrivingNoise M (t i) (g i) (U i) n
    (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2.1
  exact vector_clt_of_row_L2
    (x := fun n ω i => generalDrivingNoise M (t i) (g i) (U i) n ω)
    (y := fun n ω i => recordSourceValue M (k i) (t i) (f i) n ω)
    (generalDrivingNoise_vector_clt M hH t g U
      (fun i => (h i).1) (fun i => (h i).2.1) (fun i => (h i).2.2))
    hx (fun n i => measurable_recordSourceValue M (k i) (t i) (f i) (hf i) (bf i) n)
    (fun i => recordSource_comparison_L2 M hF bF i₁ h₁ (k i) (t i) (f i)
      (hf i) (bf i) (hspan i) (fun n => hx n i))

end NestedSampling
