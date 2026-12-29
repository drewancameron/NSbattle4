module

public import ParticleBatchNoiseEquation
public import RefreshNoiseMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Second moments of the two-death backward field

For G2T.52, each projected pair is orthogonal to all previous pairs
and to the initial cloud, given the pre-seed history. Its conditional
variance is at most twice the square of the test bound. Only completed
pairs enter the backward field. Their count k satisfies 2k/N ≤ t even
when t lies strictly inside the next cell. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem completed_fraction_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (completed n t : ℝ) * fraction n ≤ t :=
  (sequential_le_time n _).trans (time_completed_le n ht)

theorem integral_innovation_sq_le (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (innovation S n k f ω)^2 ∂runLaw M n) ≤ 2 * B^2 := by
  let μ := runLaw M n
  let X := innovation S n k f
  have hbb : BB f := ⟨hf,B,hb⟩
  have he : μ[X * X | historyFiltration M n k] =ᵐ[μ] birthPredictableCov S n k f f :=
    condExp_innovation_cov S n k hbb hbb
  have hbound (x) : |(f*f) x| ≤ B^2 := by
    simpa only [Pi.mul_apply, ← sq, abs_sq] using
      (sq_le_sq.mpr ((hb x).trans (le_abs_self B)))
  simp_rw [sq (innovation S n k f _)]
  calc
    _ = ∫ ω, μ[X * X | historyFiltration M n k] ω ∂μ :=
      (integral_condExp ((historyFiltration M n).le k)).symm
    _ ≤ ∫ _ω, 2 * B^2 ∂μ := by
      apply integral_mono_ae integrable_condExp (integrable_const _)
      filter_upwards [he] with ω hw
      rw [hw]
      unfold birthPredictableCov
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_self_nonneg _)).trans
        ((le_abs_self _).trans (abs_prediction_le S _ _ hbound))) (by norm_num)
    _ = _ := by simp

private theorem integral_initial_sq_le (n : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (centeredRecord S n ω 0 f)^2 ∂runLaw M n) ≤ B^2 := by
  let Z (x : Label (n+1) → Point d) := (Real.sqrt (population (n+1)) *
    ((∑ i, f (x i)) / population (n+1) - ∫ y, f y ∂M.prior))^2
  have h := S.integral_initial_add_birth_sum_sq_le (n+1) 0 hf (fun _ => f)
    (fun _ => hf) hb (fun _ => hb)
  simp only [Finset.range_zero, Finset.sum_empty, zero_div, add_zero, Nat.cast_zero, one_mul] at h
  change (∫ ω : NestedSampling.Noise M.toSamplerData (n+1), Z ω.1
    ∂NestedSampling.runLaw M.toSamplerData (n+1)) ≤ B^2 at h
  simp only [centeredRecord_zero, runLaw, NestedSampling.runLaw] at h ⊢
  rw [integral_fun_fst Z, probReal_univ, one_smul] at h
  let : SigmaFinite (Measure.infinitePi (fun _ : ℕ => eventLaw M n)) := IsFiniteMeasure.toSigmaFinite _
  rw [integral_fun_fst Z, probReal_univ, one_smul]
  exact h

/-- A common bound B for the initial test and a deterministic triangular
array of innovation tests gives the variance budget (1 + 2k/N) B². -/
theorem integral_initial_add_innovation_sum_sq_le (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (g : ℕ → Point d → ℝ)
    (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ j x, |g j x| ≤ B) :
    (∫ ω, (centeredRecord S n ω 0 f +
      (∑ j ∈ Finset.range k, innovation S n j (g j) ω) / Real.sqrt (population (n+1)))^2
      ∂runLaw M n) ≤ (1 + k * fraction n) * B^2 := by
  let μ := runLaw M n
  let F := historyFiltration M n
  let N := population (n+1)
  let a := Real.sqrt N
  let X j := innovation S n j (g j)
  let Z (j : ℕ) (ω : Noise M n) := centeredRecord S n ω 0 f +
    (∑ l ∈ Finset.range j, X l ω) / a
  have hN : 0 < N := by unfold N population; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hN
  have ha2 : a^2 = N := Real.sq_sqrt hN.le
  have hX j : MemLp (X j) 2 μ := .of_bound
    (measurable_innovation S n j ⟨hg j,B,bg j⟩).aestronglyMeasurable _
    (ae_of_all _ (abs_innovation_le S n j (bg j)))
  have hZ j : Measurable[F j] (Z j) := by
    have hi : Measurable[F j] (fun ω : Noise M n => ω.1) :=
      (comap_measurable (history M n j)).fst
    simp only [Z, centeredRecord_zero]
    exact ((((Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hi)).div_const
      _).sub_const _).const_mul _).add ((Finset.measurable_sum _ fun l hl =>
        (measurable_innovation_succ S n l (hg l)).mono (F.mono (Finset.mem_range.mp hl))
          le_rfl).div_const _)
  have hZ₂ j : MemLp (Z j) 2 μ := by
    let m := ∫ y, f y ∂M.prior
    have hi : MemLp (fun ω => centeredRecord S n ω 0 f) 2 μ := by
      refine .of_bound (measurable_const.mul
        ((measurable_recordMean S n 0 hf).sub measurable_const)).aestronglyMeasurable
        (a * (B + |m|)) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, centeredRecord, abs_mul, abs_of_pos ha]
      refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ?_ ?_)) ha.le
      · simpa using abs_recordMean_le S n ω 0 bf
      · simp [center,m]
    simp only [Z, div_eq_mul_inv]
    exact hi.add
      ((memLp_finsetSum (Finset.range j) fun l _ => hX l).mul_const a⁻¹)
  change (∫ ω, Z k ω ^ 2 ∂μ) ≤ _
  induction k with
  | zero =>
    simpa [Z, μ] using integral_initial_sq_le S n hf bf
  | succ k ih =>
    have hXY := (hZ₂ k).integrable_mul (hX k)
    have hc : μ[Z k * X k | F k] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left (hZ k).stronglyMeasurable
        hXY ((hX k).integrable (by norm_num))).trans ?_
      filter_upwards [condExp_innovation S n k ⟨hg k,B,bg k⟩] with ω hw
      exact mul_eq_zero_of_right _ hw
    have hz : (∫ ω, Z k ω * X k ω ∂μ) = 0 :=
      (integral_condExp (f := Z k * X k) (F.le k)).symm.trans
        ((integral_congr_ae hc).trans (by simp))
    have he ω : Z (k+1) ω ^ 2 =
        Z k ω ^ 2 + (2/a) * (Z k ω * X k ω) + (X k ω)^2 / N := by
      simp only [Z, Finset.sum_range_succ, ← ha2]
      field_simp
      ring
    have h₁ := (hZ₂ k).integrable_sq
    have h₂ : Integrable (fun ω => (2/a) * (Z k ω * X k ω)) μ := hXY.const_mul _
    have h₁₂ : Integrable (fun ω => Z k ω ^ 2 + (2/a) * (Z k ω * X k ω)) μ := h₁.add h₂
    simp_rw [he]
    rw [integral_add h₁₂ ((hX k).integrable_sq.div_const N), integral_add h₁ h₂,
      integral_const_mul, hz, mul_zero, add_zero]
    rw [integral_div]
    refine (add_le_add ih (div_le_div_of_nonneg_right
      (integral_innovation_sq_le S n k (hg k) (bg k)) hN.le)).trans_eq ?_
    rw [Nat.cast_succ]
    unfold N fraction
    ring

/-- G2T.52 under the batch row law. Each completed pair uses its own
event time, and the bound is uniform in the row and the terminal time on [0,H]. -/
theorem integral_backwardNoise_sq_le {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, (backwardNoise S t f n ω)^2 ∂runLaw M n) ≤
      (1+H) * Real.exp (4*H) * C^2 := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hmeas (s : ℝ) (hs : 0 ≤ s) : Measurable (refreshBackward M S.moves s t f) := by
    rcases le_total s t with h | h
    · exact (refreshBackwardRegular_of_model M S.moves S.markov_moves t f hf ⟨C,hb⟩ s t hs h le_rfl).1
    · rwa [refreshBackward_eq_of_le M S.moves h]
  have hbound (s : ℝ) (hs : 0 ≤ s) (x) : |refreshBackward M S.moves s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (S.abs_backward_le_exp hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [refreshBackward_eq_of_le M S.moves h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let s (j : ℕ) := time n (j+1)
  have hs (j) : 0 ≤ s j := time_nonneg n _
  have h := integral_initial_add_innovation_sum_sq_le S n (completed n t) (hmeas 0 le_rfl)
    (fun j => refreshBackward M S.moves (s j) t f) (fun j => hmeas _ (hs j)) (hbound 0 le_rfl)
    (fun j => hbound _ (hs j))
  have hk := (completed_fraction_le n ht.1).trans ht.2
  apply h.trans ((mul_le_mul_of_nonneg_right (add_le_add_right hk 1) (sq_nonneg B)).trans_eq ?_)
  rw [show 4*H = 2*H + 2*H by ring, Real.exp_add]
  dsimp [B]
  ring

/-- A fixed-row envelope on the full time interval; its growth in N is harmless
for parameter integration at fixed N. -/
theorem abs_backwardNoise_le (n : ℕ) (ω : Noise M n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |backwardNoise S t f n ω| ≤ 2 * Real.sqrt (population (n+1)) * (1+H) * (C * Real.exp (2*H)) := by
  let N := population (n+1)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hU {s : ℝ} (hs : 0 ≤ s) (x) : |refreshBackward M S.moves s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (S.abs_backward_le_exp hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [refreshBackward_eq_of_le M S.moves h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  have hprior : |∫ x, refreshBackward M S.moves 0 t f x ∂M.prior| ≤ B :=
    (norm_integral_le_of_norm_le_const (μ := M.prior) (f := refreshBackward M S.moves 0 t f) (C := B)
      (ae_of_all _ (hU le_rfl))).trans_eq (by simp)
  have hlive : |(∑ i, refreshBackward M S.moves 0 t f (ω.1 i)) / N| ≤ B := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hU le_rfl (ω.1 i))).trans_eq
      (by simp [Label, N, population, nsmul_eq_mul, mul_comm]))
  have hk : (completed n t : ℝ) * 2 ≤ N * H := by
    have h := (completed_fraction_le n ht.1).trans ht.2
    rw [fraction, ← mul_div_assoc, div_le_iff₀ hN, mul_comm H] at h
    exact h
  let η (j : ℕ) := innovation S n j (refreshBackward M S.moves (time n (j+1)) t f) ω
  have hη (j : ℕ) : |η j| ≤ 4*B := abs_innovation_le S n j (hU (time_nonneg n _)) ω
  have hsum : |∑ j ∈ Finset.range (completed n t), η j| ≤ N * H * (2*B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hη j)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*B))
  rw [backwardNoise, generalDrivingNoise, centeredRecord_zero]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hlive hprior)) hroot.le)
    (div_le_div_of_nonneg_right hsum hroot.le)).trans_eq
  change Real.sqrt N * (B+B) + N*H*(2*B)/Real.sqrt N = 2*Real.sqrt N*(1+H)*B
  field_simp
  nlinarith only [Real.sq_sqrt hN.le, show Real.sqrt N ^ 2 * (H*B) = N*(H*B)
    by rw [Real.sq_sqrt hN.le], show Real.sqrt N ^ 2 * B = N * B by rw [Real.sq_sqrt hN.le]]

end ParticleReview.Batch
