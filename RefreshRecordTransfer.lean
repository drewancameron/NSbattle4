module

public import RefreshNoiseMoment
public import RefreshDrivingCLT
public import JointRecordSourceFiniteCLT
import RefreshSourceVariance

/-! # Joint finite-dimensional transfer on scheduled rows (G4.65–68)

Initialization, the record and the interpolated innovations may be tested
against unrelated bounded Borel functions. The only comparison required is
for the selected record coordinates at their own deterministic times.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Initialization is held constant as the clock varies. -/
def recordSourceValue (k : RecordSourceKind) (t : ℝ) (f : Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match k with
  | .record => S.centeredRecord n ω t f
  | .initial => Real.sqrt (population n) * (NestedSampling.liveMean M.toSamplerData n ω 0 f - ∫ x, f x ∂M.prior)
  | .innovation => Real.sqrt (population n) * S.birthNoiseAt n f t ω

def recordSourceInitial (k : RecordSourceKind) (t : ℝ) (f : Point d → ℝ) :
    Point d → ℝ :=
  match k with
  | .record => refreshBackward M S.moves 0 t f
  | .initial => f
  | .innovation => fun _ => 0

/-- The sum and covariance truncate each curve at its own terminal time. -/
def recordSourceCurve (k : RecordSourceKind) (t : ℝ) (f : Point d → ℝ) :
    ℝ → Point d → ℝ :=
  match k with
  | .record => fun s => refreshBackward M S.moves s t f
  | .initial => fun _ _ => 0
  | .innovation => fun _ => f

theorem recordSource_regular {H : ℝ} (k : RecordSourceKind) (t : ClockInterval H)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    let g := S.recordSourceInitial k t f
    let U := S.recordSourceCurve k t f
    Measurable g ∧ (∃ B : ℝ, ∀ x, |g x| ≤ B) ∧
      (∀ s ∈ Icc 0 H, Measurable (U s)) ∧
      (∃ B : ℝ, ∀ s ∈ Icc 0 H, ∀ x, |U s x| ≤ B) ∧ UniformTimeTest H U := by
  cases k with
  | record =>
    obtain ⟨hm,⟨B,hb⟩,hu⟩ := S.backward_testCurve_on_horizon t f hf bf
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

theorem measurable_recordSourceValue (k : RecordSourceKind) (t : ℝ)
    (f : Point d → ℝ) (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (n : ℕ) :
    Measurable (S.recordSourceValue k t f n) := by
  cases k with
  | record =>
    exact S.measurable_centeredRecord_param n measurable_id measurable_const
      (f := fun _ => f) (hf.comp measurable_snd)
  | initial =>
    exact ((measurable_liveMean M.toSamplerData n 0 hf).sub_const (∫ x, f x ∂M.prior)).const_mul
      (Real.sqrt (population n))
  | innovation =>
    let D := M.toSamplerData
    have hm (j : ℕ) : Measurable (S.birthInnovation n j f) :=
      (S.measurable_birthInnovation_completed n j f hf bf).mono ((completedFiltration D n).le _) le_rfl
    have hs : Measurable (S.birthNoiseSum n f (completed n t)) :=
      Finset.measurable_sum _ (fun j _ => hm j)
    have hW : Measurable (S.birthNoiseAt n f t) :=
      (hs.add ((hm (completed n t)).const_mul (population n*t-completed n t))).div_const (population n)
    exact hW.const_mul (Real.sqrt (population n))

/-- G4.65 for records, exact equality for initial tests and the deterministic
G3.47 partial-cell error for innovations. -/
theorem recordSource_comparison_L2
    {H : ℝ} (k : RecordSourceKind) (t : ClockInterval H) (f : Point d → ℝ)
    (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hc : k = .record → Tendsto (fun n => lpNorm (fun ω => S.recordComparisonError n ω t f)
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hm : ∀ n, Measurable (S.generalDrivingNoise t (S.recordSourceInitial k t f)
      (S.recordSourceCurve k t f) n)) :
    let E (n : ℕ) (ω : Noise M.toSamplerData n) := S.recordSourceValue k t f n ω -
      S.generalDrivingNoise t (S.recordSourceInitial k t f) (S.recordSourceCurve k t f) n ω
    (∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  cases k with
  | record =>
    intro E
    refine ⟨fun n => ?_, hc rfl⟩
    have hE : Measurable (E n) := (S.measurable_recordSourceValue .record t f hf bf n).sub (hm n)
    obtain ⟨C,hC⟩ := bf
    exact MemLp.of_bound hE.aestronglyMeasurable _ (ae_of_all _ fun ω =>
      (abs_sub ..).trans (add_le_add (S.abs_centeredRecord_le n ω t.2.1 hf hC)
        (S.abs_backwardNoise_le n ω t.2 hC)))
  | initial =>
    simp [recordSourceValue,recordSourceInitial,recordSourceCurve,generalDrivingNoise,
      birthInnovation,S.survivorRefreshMean_zero]
  | innovation =>
    intro E
    have hE n : Measurable (E n) := (S.measurable_recordSourceValue .innovation t f hf bf n).sub (hm n)
    obtain ⟨B,hb⟩ := bf
    let b (n : ℕ) := 2*B/Real.sqrt (population n)
    have hbound (n) (ω) : |E n ω| ≤ b n := by
      simpa only [E,b,recordSourceValue,recordSourceInitial,recordSourceCurve,generalDrivingNoise,
        NestedSampling.liveMean,Finset.sum_const_zero,zero_div,integral_zero,sub_zero,mul_zero,zero_add,birthNoiseSum]
        using S.abs_scaled_birthNoiseAt_sub_completed_le n ω t.2.1 hb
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

/-- G2T.37–39 covariance on one mixed list, including cross-covariances. -/
def recordSourceCovMatrix {H : ℝ} (k : Fin p → RecordSourceKind)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  generalDrivingCovMatrix M t (fun i => S.recordSourceInitial (k i) (t i) (f i))
    (fun i => S.recordSourceCurve (k i) (t i) (f i))

theorem recordSourceCovMatrix_posSemidef (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    (k : Fin p → RecordSourceKind) (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (S.recordSourceCovMatrix k t f).PosSemidef := by
  have h i := S.recordSource_regular (k i) (t i) (f i) (hf i) (bf i)
  obtain ⟨_,hd⟩ := S.driftBound hrev hH
  exact S.generalDrivingCovMatrix_posSemidef_of_drift hd hH t _ _
    (fun i => (h i).1) (fun i => .of_bound (h i).1.aestronglyMeasurable _
      (ae_of_all _ (h i).2.1.choose_spec)) (fun i => (h i).2.2)

/-- G4.68 finite projections with arbitrary deterministic initialization and
interpolated innovation coordinates appended to bounded Borel records. -/
theorem recordSourceValue_vector_clt_of_comparison (hrev : S.Reversible)
    {H : ℝ} (hH : 0 ≤ H) (k : Fin p → RecordSourceKind)
    (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    (hc : ∀ i, k i = .record → Tendsto (fun n => lpNorm
      (fun ω => S.recordComparisonError n ω (t i) (f i)) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i =>
      S.recordSourceValue (k i) (t i) (f i) n ω)) atTop id
      (runLaw M.toSamplerData) (multivariateGaussian 0 (S.recordSourceCovMatrix k t f)) := by
  let g i := S.recordSourceInitial (k i) (t i) (f i)
  let U i := S.recordSourceCurve (k i) (t i) (f i)
  have h i := S.recordSource_regular (k i) (t i) (f i) (hf i) (bf i)
  have hx n i := S.measurable_generalDrivingNoise (t i) (g i) (U i) n
    (h i).1 (h i).2.2.1 (h i).2.2.2.1
  exact vector_clt_of_row_L2
    (x := fun n ω i => S.generalDrivingNoise (t i) (g i) (U i) n ω)
    (y := fun n ω i => S.recordSourceValue (k i) (t i) (f i) n ω)
    (S.generalDrivingNoise_vector_clt hrev hH t g U
      (fun i => (h i).1) (fun i => .of_bound (h i).1.aestronglyMeasurable _
        (ae_of_all _ (h i).2.1.choose_spec)) (fun i => (h i).2.2))
    hx (fun n i => S.measurable_recordSourceValue (k i) (t i) (f i) (hf i) (bf i) n)
    (fun i => S.recordSource_comparison_L2 (k i) (t i) (f i)
      (hf i) (bf i) (hc i) (fun n => hx n i))

end NestedSampling.RefreshSchedule
