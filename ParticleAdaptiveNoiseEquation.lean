module

public import ParticleAdaptiveBackward
public import ParticleAdaptiveNoise
public import ParticleAdaptiveResidual
import all BackwardNoiseEquation

/-! # Exact forward equation on the adaptive row

In G2T.51 the two measures for each birth are its realised point mass
and its selected survivor kernel on the same history. The deterministic
response begins at the completion time of that birth. -/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) (c₀ c₁ κ : ℝ)

private theorem initial_backward_eq (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := S.liveMean n ω 0 g - ∫ x, g x ∂M.prior
    let g v := oracleBackward M c₀ c₁ κ 0 v (oracleGenerator M c₀ c₁ κ v f)
    IntervalIntegrable (fun v => E (g v)) volume 0 t ∧
    E (oracleBackward M c₀ c₁ κ 0 t f) = E f + ∫ v in 0..t, E (g v) := by
  intro E g
  apply oracleBackward_measure_pair M c₀ c₁ κ (recordMeasureAt M n ω 0) M.prior E _ le_rfl ht hf hb
  intro h hh B b
  rw [integral_recordMeasureAt_bounded M n ω le_rfl hh b]
  simp [E, NestedSampling.recordAt, NestedSampling.recordMean, completed]
  rfl

private theorem innovation_backward_eq (n j : ℕ)
    (ω : Noise M.toSamplerData n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    let E (g : Point d → ℝ) := S.birthInnovation n j g ω
    let g v := oracleBackward M c₀ c₁ κ s v (oracleGenerator M c₀ c₁ κ v f)
    IntervalIntegrable (fun v => E (g v)) volume s t ∧
    E (oracleBackward M c₀ c₁ κ s t f) = E f + ∫ v in s..t, E (g v) := by
  intro E g
  apply oracleBackward_measure_pair M c₀ c₁ κ (Measure.dirac (S.birth n ω (j+1)))
    (S.survivorKernel n j (S.live n ω j,(ω.2 j).1)) E _ hs hst hf hb
  intro h hh B b
  rw [integral_dirac, S.integral_survivorKernel n j _ _ _ hh b]
  rfl

/-- G2T.51 on each realized row. Each event enters at its completed time
(j+1)/N, where its backward test starts. The initial term uses the same run. -/
theorem backwardNoise_eq_initial_add_completed_add_integral (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    IntervalIntegrable (fun v => S.backwardNoise c₀ c₁ κ v (oracleGenerator M c₀ c₁ κ v f) n ω) volume 0 t ∧
    S.backwardNoise c₀ c₁ κ t f n ω = Real.sqrt (population n) *
      (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) +
      S.birthNoiseSum n f (completed n t) ω / Real.sqrt (population n) +
      ∫ v in 0..t, S.backwardNoise c₀ c₁ κ v (oracleGenerator M c₀ c₁ κ v f) n ω := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let J := Finset.range (completed n t)
  let a (j : ℕ) := ((j+1:ℕ) : ℝ) / N
  let A (v : ℝ) := oracleGenerator M c₀ c₁ κ v f
  let I (g : Point d → ℝ) := S.liveMean n ω 0 g - ∫ x, g x ∂M.prior
  let init (v : ℝ) := I (oracleBackward M c₀ c₁ κ 0 v (A v))
  let F (j : ℕ) (v : ℝ) := S.birthInnovation n j (oracleBackward M c₀ c₁ κ (a j) v (A v)) ω
  let P (j : ℕ) (v : ℝ) := if a j ≤ v then F j v else 0
  have hclock (j : ℕ) (v : ℝ) : a j ≤ v ↔ j < completed n v := by
    rw [show j < completed n v ↔ j+1 ≤ ⌊N*v⌋₊ from Iff.rfl,
      Nat.le_floor_iff' (Nat.succ_ne_zero _), mul_comm N v]
    exact div_le_iff₀ hN
  have ha (j) : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hN.le
  have hinit : IntervalIntegrable init volume 0 t ∧
      I (oracleBackward M c₀ c₁ κ 0 t f) = I f + ∫ v in 0..t, init v := S.initial_backward_eq c₀ c₁ κ n ω ht hf hb
  have hP (j) (hj : j ∈ J) : IntervalIntegrable (P j) volume 0 t ∧
      S.birthInnovation n j (oracleBackward M c₀ c₁ κ (a j) t f) ω =
        S.birthInnovation n j f ω + ∫ v in 0..t, P j v := by
    have h := (hclock j t).mpr (Finset.mem_range.mp hj)
    obtain ⟨hi,he⟩ := S.innovation_backward_eq c₀ c₁ κ n j ω (ha j) h hf hb
    obtain ⟨hi',he'⟩ := integrate_from_event (ha j) h hi
    exact ⟨hi',he.trans (congrArg (_ + ·) he'.symm)⟩
  have heq (v : ℝ) (hv : v ∈ Icc 0 t) : S.backwardNoise c₀ c₁ κ v (A v) n ω =
      Real.sqrt N * init v + (∑ j ∈ J, P j v) / Real.sqrt N := by
    have hsub : Finset.range (completed n v) ⊆ J :=
      Finset.range_mono (Nat.floor_mono (mul_le_mul_of_nonneg_left hv.2 hN.le))
    have hsum : (∑ j ∈ Finset.range (completed n v), F j v) = ∑ j ∈ J, P j v := by
      calc
        _ = ∑ j ∈ Finset.range (completed n v), P j v := by
          apply Finset.sum_congr rfl
          exact fun j hj => (ite_eq_left ((hclock j v).mpr (Finset.mem_range.mp hj))).symm
        _ = _ := Finset.sum_subset hsub (fun j _ hj =>
          ite_eq_right (fun h => hj (Finset.mem_range.mpr ((hclock j v).mp h))))
    exact congrArg (fun y => Real.sqrt N * init v + y / Real.sqrt N) hsum
  have hsum : IntervalIntegrable (fun v => ∑ j ∈ J, P j v) volume 0 t := by
    rw [show (fun v => ∑ j ∈ J, P j v) = ∑ j ∈ J, P j by ext v; simp]
    exact IntervalIntegrable.sum J (fun j hj => (hP j hj).1)
  have hi : IntervalIntegrable (fun v => Real.sqrt N * init v) volume 0 t :=
    hinit.1.const_mul _
  have hb' : IntervalIntegrable (fun v => (∑ j ∈ J, P j v) / Real.sqrt N) volume 0 t := by
    simpa only [div_eq_mul_inv] using hsum.mul_const (Real.sqrt N)⁻¹
  have eq' := fun v (hv : v ∈ Ioo 0 t) => heq v ⟨hv.1.le,hv.2.le⟩
  refine ⟨(hi.add hb').congr_uIoo (uIoo_of_le ht ▸ fun v hv => (eq' v hv).symm), ?_⟩
  have hsumEq : (∑ j ∈ J, S.birthInnovation n j (oracleBackward M c₀ c₁ κ (a j) t f) ω) =
      (∑ j ∈ J, S.birthInnovation n j f ω) + ∑ j ∈ J, ∫ v in 0..t, P j v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => (hP j hj).2)
  rw [intervalIntegral.integral_congr_Ioo_of_le ht eq', intervalIntegral.integral_add hi hb',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun j hj => (hP j hj).1)]
  change Real.sqrt N * I (oracleBackward M c₀ c₁ κ 0 t f) +
      (∑ j ∈ J, S.birthInnovation n j (oracleBackward M c₀ c₁ κ (a j) t f) ω) / Real.sqrt N =
    Real.sqrt N * I f + (∑ j ∈ J, S.birthInnovation n j f ω) / Real.sqrt N +
      (Real.sqrt N * (∫ v in 0..t, init v) + _ / Real.sqrt N)
  rw [hinit.2, hsumEq]
  ring

/-- Subtract G2T.51 from G2T.54 before iterating at fixed terminal time. -/
theorem centeredRecord_sub_backwardNoise_eq_residual_add_integral (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    S.centeredRecord n ω t f - S.backwardNoise c₀ c₁ κ t f n ω = S.recordComparisonResidual c₀ c₁ κ n ω t f +
      ∫ v in 0..t, S.centeredRecord n ω v (oracleGenerator M c₀ c₁ κ v f) -
        S.backwardNoise c₀ c₁ κ v (oracleGenerator M c₀ c₁ κ v f) n ω := by
  obtain ⟨hi,he⟩ := S.backwardNoise_eq_initial_add_completed_add_integral c₀ c₁ κ n ω ht hf hb
  rw [recordComparisonResidual,
    intervalIntegral.integral_sub (S.intervalIntegrable_centeredRecord_generator c₀ c₁ κ n ω ht hf hb) hi, he]
  ring

end ParticleReview.AdaptiveRule
