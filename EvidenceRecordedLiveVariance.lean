module

public import LiveSupMoments
public import EvidenceFittedVariance

/-! # Estimating a birth variance from the recorded post-replacement live cloud

G5.61 uses fluid variances of deterministic tests. The empirical variance
here has divisor N and uses the completed event, including event zero.
G5.63–64 gives a uniform bound for each fixed bounded Borel test.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- The observed population variance of the N live values. No fresh draws
are used. -/
def recordedLiveVariance (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) (f : Point d → ℝ) : ℝ :=
  testCov (liveMean M.toSamplerData n ω (completed n s)) f f

theorem abs_recordedLiveMean_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (s : ℝ) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |liveMean M.toSamplerData n ω (completed n s) f| ≤ B := by
  rw [liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_iff₀ (by positivity)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ => hb _)).trans_eq
    (by simp [Label,mul_comm]))

private theorem fluid_bound (M : Model d) {s : ℝ} (hs : 0 ≤ s)
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |fluidLiveMean M s f| ≤ B :=
  abs_massCutMean_le M (a := r s)
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩ hb

private theorem live_error_envelope (M : Model d) {H : ℝ} (hH : 0 ≤ H) (B : ℝ) :
    ∃ C : ℝ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) → ∀ n,
      ∃ Z : Noise M.toSamplerData n → ℝ, Integrable Z (runLaw M.toSamplerData n) ∧
      (∫ ω, Z ω ∂runLaw M.toSamplerData n) ≤ C / Real.sqrt (population n) ∧
      ∀ ω, ∀ s ∈ Icc 0 H,
        |liveMean M.toSamplerData n ω (completed n s) f - fluidLiveMean M s f| ≤ Z ω := by
  obtain ⟨C,hC⟩ := live_sup_moment_order_borel M hH 1 one_pos B
  refine ⟨C,?_⟩
  intro f hf hb n
  let E := fun ω s => liveMean M.toSamplerData n ω (completed n s) f - fluidLiveMean M s f
  let R := Real.sqrt (population n)
  let X := supError H (fun ω s => R * E ω s)
  have hR : 0 < R := by unfold R population; positivity
  have hm : MemLp X 1 (runLaw M.toSamplerData n) := by simpa using (hC hf hb n).1
  have hl : lpNorm X 1 (runLaw M.toSamplerData n) ≤ C := by simpa using (hC hf hb n).2
  refine ⟨fun ω => ‖X ω‖ / R, (hm.integrable le_rfl).norm.div_const _, ?_, ?_⟩
  · rw [integral_div, ← lpNorm_one_eq_integral_norm hm.aestronglyMeasurable]
    exact div_le_div_of_nonneg_right hl hR.le
  · intro ω s hs
    have hbound : BddAbove (range (fun t : ClockInterval H => |R * E ω t|)) := by
      refine ⟨R * (B+B), forall_mem_range.mpr fun t => ?_⟩
      rw [abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (abs_recordedLiveMean_le M n ω t hb) (fluid_bound M t.2.1 hb))) hR.le
    have h := le_ciSup hbound (⟨s,hs⟩ : ClockInterval H)
    rw [abs_mul, abs_of_pos hR] at h
    exact (le_div_iff₀' hR).mpr (h.trans (le_abs_self (X ω)))

/-- One envelope constant works for every deterministic test of size B.
Each individual envelope controls all times, including both endpoints. -/
theorem recordedLiveVariance_envelope (M : Model d) {H : ℝ} (hH : 0 ≤ H) (B : ℝ) :
    ∃ C : ℝ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) → ∀ n,
      ∃ Z : Noise M.toSamplerData n → ℝ, Integrable Z (runLaw M.toSamplerData n) ∧
      (∫ ω, Z ω ∂runLaw M.toSamplerData n) ≤ C / Real.sqrt (population n) ∧
      ∀ ω, ∀ s ∈ Icc 0 H, |recordedLiveVariance M n ω s f -
        testCov (fluidLiveMean M s) f f| ≤ Z ω := by
  obtain ⟨C,hC⟩ := live_error_envelope M hH B
  obtain ⟨D,hD⟩ := live_error_envelope M hH (B*B)
  refine ⟨D + (B+B)*C,?_⟩
  intro f hf hb n
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨Y,hi,hy,hy'⟩ := hC hf hb n
  obtain ⟨Z,hj,hz,hz'⟩ := hD (hf.mul hf) (fun x => by
    rw [Pi.mul_apply,abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (hb x)) n
  refine ⟨fun ω => Z ω + (B+B)*Y ω, hj.add (hi.const_mul _), ?_, ?_⟩
  · rw [integral_add hj (hi.const_mul _), integral_const_mul, add_div, mul_div_assoc]
    exact add_le_add hz (mul_le_mul_of_nonneg_left hy (by positivity))
  · intro ω s hs
    let a := liveMean M.toSamplerData n ω (completed n s) f
    let b := fluidLiveMean M s f
    have h : |a*a - b*b| ≤ (B+B)*Y ω := by
      rw [show a*a-b*b = (a+b)*(a-b) by ring, abs_mul]
      exact mul_le_mul ((abs_add_le ..).trans (add_le_add
        (abs_recordedLiveMean_le M n ω s hb) (fluid_bound M hs.1 hb))) (hy' ω s hs)
        (abs_nonneg _) (by positivity)
    unfold recordedLiveVariance testCov
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add (hz' ω s hs) h)

private theorem root_bound_tendsto (C : ℝ) :
    Tendsto (fun n => C / Real.sqrt (population n)) atTop (𝓝 0) :=
  Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)) _

/-- Uniform consistency under the actual physical row law. The test need
only be bounded and Borel. It is fixed before observing the cloud. -/
theorem recordedLiveVariance_uniform_lln (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ s ∈ Icc 0 H,
      ε ≤ |recordedLiveVariance M n ω s f - testCov (fluidLiveMean M s) f f|}) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := recordedLiveVariance_envelope M hH B
  apply (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mp
  have h := (root_bound_tendsto C).div_const ε
  rw [zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => ENNReal.toReal_nonneg)
  intro n
  obtain ⟨Z,hi,hz,he⟩ := hC hf hb n
  have hn (ω) := (abs_nonneg _).trans (he ω 0 ⟨le_rfl,hH⟩)
  apply (le_div_iff₀' hε).mpr
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi ε).trans hz)
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine measureReal_mono ?_
  rintro ω ⟨s,hs,hs'⟩
  exact hs'.trans (he ω s hs)

theorem recordedLikelihoodVariance_uniform_lln (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ s ∈ Icc 0 H,
      ε ≤ |recordedLiveVariance M n ω s M.likelihood -
        testCov (fluidLiveMean M s) M.likelihood M.likelihood|}) atTop (𝓝 0) :=
  recordedLiveVariance_uniform_lln M hH (f := M.likelihood) M.toSamplerData.likelihood_measurable
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)) hε

end NestedSampling
