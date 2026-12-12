module

public import BirthBracketLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Uniform survivor predictions for bounded Borel tests -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

private abbrev prediction (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n) :=
  survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1

private theorem prediction_contraction (M : Model d) (n k : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, |prediction M n k ω f - prediction M n k ω g| ≤
      prediction M n k ω (fun x => |f x - g x|) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let F := deletionSigma D n k
  let X (ω : Noise D n) := f (birth D n ω (k+1))
  let Y (ω : Noise D n) := g (birth D n ω (k+1))
  have hsub := condExp_sub (borelBirthLaw D n k f hf ⟨B,bf⟩).2.1
    (borelBirthLaw D n k g hg ⟨C,bg⟩).2.1 F
  have hdiff := condExp_birth D n k (fun x => |f x - g x|)
    (continuous_abs.measurable.comp (hf.sub hg))
    ⟨B+C, fun x => by simpa only [abs_abs] using (abs_sub _ _).trans (add_le_add (bf x) (bg x))⟩
  filter_upwards [condExp_birth D n k f hf ⟨B,bf⟩, condExp_birth D n k g hg ⟨C,bg⟩, hsub,
    abs_condExp_ae_le_condExp_abs (μ := μ) (m := F) (X-Y), hdiff] with ω hx hy hxy hle he
  change |μ[X-Y | F] ω| ≤ μ[|X-Y| | F] ω at hle
  change μ[X-Y | F] ω = μ[X | F] ω - μ[Y | F] ω at hxy
  exact (hle.trans_eq he).trans_eq' (by rw [hxy, hx, hy])

/-- The uniform error in approximating a bounded Borel test in the actual
survivor predictions is controlled by its prior L¹ approximation error. -/
theorem survivor_prediction_approximation_tail (M : Model d) {H a : ℝ} (hH : 0 ≤ H)
    (ha : 0 < a) (n : ℕ) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    (runLaw M.toSamplerData n).real {ω | ∃ k ≤ ⌈population n*H⌉₊,
      a ≤ |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f -
        survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 g|} ≤
      (2 * Real.exp ((2 : ℝ)^M.T * (2*H+1)) * 2^M.T / a) * ∫ x, |f x-g x| ∂M.prior := by
  let J := ⌈population n * H⌉₊
  let h (x : Point d) := |f x-g x|
  have hm : Measurable h := continuous_abs.measurable.comp (hf.sub hg)
  have hp : 0 ≤ h := fun _ => abs_nonneg _
  have hb (x) : |h x| ≤ B+C := by simpa [h] using (abs_sub _ _).trans (add_le_add (bf x) (bg x))
  let E := (attemptEnvelope M)^[M.T] h
  obtain ⟨hE, hpE, hbE⟩ := iterate_attemptEnvelope_properties M M.T hm hp hb
  let R (ω : Noise M.toSamplerData n) := recordMean M n ω J E
  have hle : (runLaw M.toSamplerData n).real {ω | ∃ k ≤ J, a ≤
      |prediction M n k ω f - prediction M n k ω g|} ≤
      (runLaw M.toSamplerData n).real {ω | a/2 ≤ R ω} := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr fun k => prediction_contraction M n k hf hg bf bg] with ω hj
    rintro ⟨k,hk,hbad⟩
    have hN : 0 < population n := by unfold population; positivity
    have hr : 0 ≤ R ω := recordMean_nonneg M n ω J hpE
    have hP := (div_le_iff₀ hN).mp (survivorBirthMean_div_le_record M n k ω hm hp hb)
    have he : recordMean M n ω k E ≤ R ω := monotone_recordMean M n ω hpE hk
    have hrN : population n ≤ 2 * ((n : ℝ)+1) := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : 0 < (n : ℝ)+1 := by positivity
    have h' : a ≤ R ω / ((n:ℝ)+1) * population n :=
      (hbad.trans ((hj k).trans hP)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right he hden.le) hN.le)
    have h'' := h'.trans (mul_le_mul_of_nonneg_left hrN (div_nonneg hr hden.le))
    field_simp at h''
    change a/2 ≤ R ω
    nlinarith [hden, mul_pos hden (show 0 < a from ha)]
  apply hle.trans
  have ht := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => recordMean_nonneg M n ω J hpE)
    (integrable_recordMean M n J hE hbE) (a/2)
  have hmean := integral_recordMean_le_horizon M n J hH le_rfl hE hpE hbE
  rw [integral_iterate_attemptEnvelope M M.T hm hp hb] at hmean
  change (runLaw M.toSamplerData n).real {ω | a/2 ≤ R ω} ≤ _
  calc
    _ ≤ (Real.exp ((2 : ℝ)^M.T * (2*H+1)) * (2^M.T * ∫ x, h x ∂M.prior)) / (a/2) :=
      (le_div_iff₀ (half_pos ha)).mpr ((mul_comm ..).le.trans (ht.trans hmean))
    _ = _ := by dsimp only [h]; ring

private theorem abs_fluid_sub_le (M : Model d) {H : ℝ} (t : ClockInterval H)
    {f g : Point d → ℝ} (hf : Integrable f M.prior) (hg : Integrable g M.prior) :
    |fluidLiveMean M t f - fluidLiveMean M t g| ≤ Real.exp H * ∫ x, |f x - g x| ∂M.prior := by
  rw [fluidLiveMean_eq_setIntegral, fluidLiveMean_eq_setIntegral, ← sub_div,
    ← integral_sub hf.integrableOn hg.integrableOn, abs_div, abs_of_pos (show 0 < r t from Real.exp_pos _)]
  have hi := (norm_integral_le_integral_norm
    (μ := M.prior.restrict {x | M.mass x < r t}) (fun x => f x - g x)).trans
    (setIntegral_le_integral (hf.sub hg).norm (ae_of_all _ fun _ => norm_nonneg _))
  rw [div_eq_inv_mul, show (r (t : ℝ))⁻¹ = Real.exp t by simp [r,Real.exp_neg]]
  exact mul_le_mul (Real.exp_le_exp.mpr t.2.2) hi (abs_nonneg _) (Real.exp_pos _).le

/-- For each fixed bounded Borel test, the actual conditional prediction of
birth k+1 converges uniformly in clock time to the deterministic live mean. -/
theorem borelSurvivorPredictionLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H) (f : Point d → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ t : ClockInterval H,
      ε ≤ |fluidLiveMean M t f - survivorBirthMean M.toSamplerData
        (live M.toSamplerData n ω (completed n t)) (ω.2 (completed n t)).1 f|}) atTop (𝓝 0) := by
  obtain ⟨B,bf⟩ := hb
  have hfi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  let bad (g : Point d → ℝ) (a : ℝ) (n : ℕ) := {ω | ∃ t : ClockInterval H,
    a ≤ |fluidLiveMean M t g - prediction M n (completed n t) ω g|}
  change Tendsto (fun n => runLaw M.toSamplerData n (bad f ε n)) _ _
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  change Tendsto (fun n => (runLaw M.toSamplerData n).real (bad f ε n)) _ _
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le ENNReal.toReal_nonneg), ?_⟩
  intro δ hδ
  let a := ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let K := 2 * Real.exp ((2 : ℝ)^M.T * (2*H+1)) * 2^M.T / a
  have hK : 0 < K := by dsimp [K]; positivity
  let η := min (a / Real.exp H) ((δ/2)/K)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨g,hg,hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le hη
  have hclose : (∫ x, |f x-g x| ∂M.prior) ≤ η := hg
  have hdet (t : ClockInterval H) : |fluidLiveMean M t f-fluidLiveMean M t g| ≤ a := by
    apply (abs_fluid_sub_le M t hfi hgi).trans
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
    exact hclose.trans (min_le_left ..)
  have hcont : Tendsto (fun n => runLaw M.toSamplerData n (bad g a n)) atTop (𝓝 0) := by
    apply record_concentration_transfer M (fluidRecordPath M hH) (fluidRecordPath_concentration M hH)
    intro row hr ω hp hinj
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_survivorBirthMean_of_fluidRecordPath M hH row hr ω hp hinj g) a ha] with i hi
    rintro ⟨t,ht⟩
    exact (not_lt_of_ge ht) (hi t)
  have hsmall := ((ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr hcont
    ).eventually_lt_const (half_pos hδ)
  filter_upwards [hsmall] with n hn
  let μ := runLaw M.toSamplerData n
  let err := {ω | ∃ k ≤ ⌈population n*H⌉₊, a ≤ |prediction M n k ω f - prediction M n k ω g|}
  have htail : μ.real err ≤ δ/2 := by
    apply (survivor_prediction_approximation_tail M hH ha n hf g.continuous.measurable bf g.norm_coe_le_norm).trans
    change K * _ ≤ _
    rw [mul_comm, ← le_div_iff₀ hK]
    exact hclose.trans (min_le_right ..)
  have hsub : bad f ε n ⊆ bad g a n ∪ err := by
    rintro ω ⟨t,ht⟩
    by_contra! h
    have hg' : |fluidLiveMean M t g - prediction M n (completed n t) ω g| < a :=
      lt_of_not_ge fun h' => h (Or.inl ⟨t,h'⟩)
    have hk : completed n t ≤ ⌈population n * H⌉₊ :=
      (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity))).trans (Nat.floor_le_ceil _)
    have herr : |prediction M n (completed n t) ω f - prediction M n (completed n t) ω g| < a :=
      lt_of_not_ge fun h' => h (Or.inr ⟨_,hk,h'⟩)
    have tri := abs_sub_le (fluidLiveMean M t f) (fluidLiveMean M t g) (prediction M n (completed n t) ω f)
    have tri' := abs_sub_le (fluidLiveMean M t g) (prediction M n (completed n t) ω g) (prediction M n (completed n t) ω f)
    rw [abs_sub_comm (prediction M n (completed n t) ω g)] at tri'
    dsimp only [a] at *
    linarith [hdet t]
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le hn htail).trans_eq (add_halves δ)))

end NestedSampling
