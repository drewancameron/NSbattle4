module

public import RecordComparisonBounds
public import SimplexL2
public import BackwardEquation
import InitialObservationCLT

/-! # Gaussian finite lists for the actual centred records (G2T.50 and G2T.59) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace NestedSampling
variable {d : ℕ}

/-- At time zero the actual record equals the initial part of the backward field,
for every row and run and every fixed bounded Borel test. -/
theorem recordComparisonError_zero_time (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    recordComparisonError M n ω 0 f = 0 := by
  rw [recordComparisonError, centeredRecord_eq_initial_add_noise_add_drift M
    (H := 0) (t := 0) ⟨le_rfl,le_rfl⟩ n ω hf hb]
  simp [backwardNoise,backward_eq_of_le M (s := 0) (t := 0) le_rfl,completed,birthNoiseAt,birthNoiseSum]

/-- Coordinatewise G2T.59 transfers the backward Gaussian law to the actual
interpolated centred record on a finite list. Each coordinate retains its own
deterministic time and physical test. The row spaces may vary with `n`. -/
theorem centeredRecord_vector_clt_of_comparison (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (hc : ∀ i, Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω (t i) (f i))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (f i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) := by
  let D := M.toSamplerData
  let X (n : ℕ) (ω : Noise D n) : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i => backwardNoise M (t i) (f i) n ω)
  let Y (n : ℕ) (ω : Noise D n) : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (f i))
  let E (n : ℕ) (i : Fin p) (ω : Noise D n) := recordComparisonError M n ω (t i) (f i)
  have hx (n i) : Measurable (fun ω : Noise D n => backwardNoise M (t i) (f i) n ω) := by
    obtain ⟨C,hC⟩ := bf i
    exact measurable_backwardNoise_param M n measurable_id measurable_const
      (f := fun _ => f i) ((hf i).comp measurable_snd) (fun _ => hC)
  have hy (n i) : Measurable (fun ω : Noise D n => centeredRecord M n ω (t i) (f i)) :=
    measurable_centeredRecord_param M n measurable_id measurable_const
      (f := fun _ => f i) ((hf i).comp measurable_snd)
  have he (n i) : Measurable (E n i) := (hy n i).sub (hx n i)
  have hI (n i) : Integrable (fun ω => (E n i ω)^2) (runLaw D n) := by
    obtain ⟨C,hC⟩ := bf i
    apply MemLp.integrable_sq
    apply MemLp.of_bound (he n i).aestronglyMeasurable
      (2 * Real.sqrt (population n) * (1+(t i:ℝ)) * C +
       2 * Real.sqrt (population n) * (1+H) * (C * Real.exp (2*H)))
    apply ae_of_all
    intro ω
    exact (abs_sub _ _).trans (add_le_add (abs_centeredRecord_le M n ω (t i).2.1 (hf i) hC)
      (abs_backwardNoise_le M n ω (t i).2 hC))
  let R (n : ℕ) (ω : Noise D n) := ‖Y n ω - X n ω‖^2
  have hR (n : ℕ) (ω : Noise D n) : R n ω = ∑ i, (E n i ω)^2 := by
    simp only [R,EuclideanSpace.norm_sq_eq,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    rfl
  have hRI (n) : Integrable (R n) (runLaw D n) := by
    simp only [funext (hR n)]
    exact integrable_finsetSum _ fun i _ => hI n i
  have hlim : Tendsto (fun n => ∫ ω, R n ω ∂runLaw D n) atTop (𝓝 0) := by
    have hsum (n) : (∫ ω, R n ω ∂runLaw D n) = ∑ i, lpNorm (E n i) 2 (runLaw D n) ^ 2 := by
      simp only [hR,integral_finsetSum _ (fun i _ => hI n i),lpNorm_two_sq_eq_integral_sq _ (he _ _)]
    simpa only [hsum,zero_pow (by omega : 2 ≠ 0),Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => (hc i).pow 2))
  apply tendstoInDistribution_of_row_perturbation (X := X) (Y := Y)
    (backwardNoise_vector_clt_of_model M hH t f hf bf)
    (fun n => (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hy n)))
    (fun n => (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hx n)))
  intro ε hε
  have hlim' : Tendsto (fun n => (∫ ω, R n ω ∂runLaw D n) / ε^2) atTop (𝓝 0) :=
    by simpa using hlim.div_const (ε^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim') (fun _ => bot_le)
  intro n
  let μ := runLaw D n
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

/-- The backward linearized generator kills constants at every nonnegative time.
The trace at a positive time uses the physical unit shell normalization. -/
theorem backwardGenerator_const (M : Model d) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    backwardGenerator M t (fun _ => c) = (fun _ => 0) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [backwardGenerator]
  have hr : r t ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hτ := surface_unit_of_model M _ hr
  simp only [tau,one_mul] at hτ
  have hτc : tau M (r t) (fun _ => c) = c := by simp [tau,integral_const_mul,hτ]
  have hK : attemptTest M (r t) (fun _ => c) = (fun _ => c) := by
    funext x
    unfold attemptTest
    simp only [← add_mul,add_sub_cancel,one_mul,integral_const,probReal_univ,one_smul]
  have hP : replacementTest M (r t) (fun _ => c) = (fun _ => c) := Function.iterate_fixed hK M.T
  funext x
  simp [backwardGenerator,ht.ne',hP,hτc,cutTest]

/-- The backward propagator fixes a constant on every physical time interval. -/
theorem backward_const (M : Model d) {s : ℝ} (hs : 0 ≤ s) (t c : ℝ) :
    backward M s t (fun _ => c) = (fun _ => c) := by
  rcases le_total t s with h | h
  · exact backward_eq_of_le M h _
  funext x
  rw [backward_eq_add_integral_generator M hs h measurable_const (C := |c|) (fun _ => le_rfl)]
  have he : (Ioo s t).EqOn (fun v => backward M s v (backwardGenerator M v (fun _ => c)) x)
      (fun _ => 0) := by
    intro v hv
    change backward M s v (backwardGenerator M v (fun _ => c)) x = 0
    rw [backwardGenerator_const M (hs.trans hv.1.le) c]
    apply abs_nonpos_iff.mp
    simpa only [zero_mul] using abs_backward_le_exp M hs hv.1.le (C := 0)
      (f := fun _ => 0) (fun _ => by simp) x
  rw [intervalIntegral.integral_congr_Ioo_of_le h he]
  simp

/-- For every observation time, the constant-test comparison holds exactly on
every run. Both historical records have mass `1+t`, and all centred source terms vanish. -/
theorem recordComparisonError_const (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    recordComparisonError M n ω t (fun _ => c) = 0 := by
  let D := M.toSamplerData
  have hN : 0 < population n := by unfold population; positivity
  have hν := (borelInflow_fluidRecordLaw M t).1.mass t ⟨ht,le_rfl⟩
  have hXi : centeredRecord M n ω t (fun _ => c) = 0 := by
    simp [centeredRecord,recordAt_const,← integral_fluidRecordLaw,integral_const,hν,smul_eq_mul]
  have hη (k : ℕ) : birthInnovation D n k (fun _ => c) ω = 0 := by
    simp [birthInnovation,survivorBirthMean,walkTest,nsmul_eq_mul]
    field_simp
    ring
  have hU (k : ℕ) := backward_const M (s := ((k+1 : ℕ):ℝ) / population n) (by positivity) t c
  have hinit : liveMean D n ω 0 (fun _ => c) = c := by
    simp [liveMean,Label,nsmul_eq_mul]
    field_simp
  dsimp only [D] at hinit hη
  simp only [recordComparisonError,hXi,backwardNoise,hU,backward_const M (s := 0) le_rfl,hinit,
    integral_const,probReal_univ,one_smul,hη,Finset.sum_const_zero,zero_div,sub_self,mul_zero,add_zero]

/-- Unconditional finite lists may combine arbitrary initial tests with constant
records at any deterministic time. -/
theorem centeredRecord_vector_clt_initial_or_const (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {p : ℕ} (t : Fin p → ClockInterval H) (f : Fin p → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C)
    (hcase : ∀ i, (t i : ℝ) = 0 ∨ ∃ c : ℝ, f i = fun _ => c) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (f i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t f)) := by
  apply centeredRecord_vector_clt_of_comparison M hH t f hf bf
  intro i
  have hz (n ω) : recordComparisonError M n ω (t i) (f i) = 0 := by
    rcases hcase i with ht | ⟨c,hc⟩
    · obtain ⟨C,hC⟩ := bf i
      rw [ht,recordComparisonError_zero_time M n ω (hf i) hC]
    · rw [hc,recordComparisonError_const M n ω (t i).2.1]
  simp only [hz,lpNorm_fun_zero]
  exact tendsto_const_nhds

end NestedSampling
