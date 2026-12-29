module

public import ParticleGrowingNoiseEquation
public import ParticleGrowingChildInnovation
public import RefreshNoiseMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Second moments of the growing-batch backward field

G2T.52 on the child filtration. Each child is orthogonal to the initial
cloud and every earlier child. The conditional variance bound is B².
Only completed batches enter the field, with total weight at most t. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem completed_fraction_le (k : Width n) {t : ℝ} (ht : 0 ≤ t) :
    (completed k t : ℝ) * fraction k ≤ t :=
  (sequential_le_time k _).trans (time_completed_le k ht)

theorem integral_childInnovation_sq_le (k : Width n) (q : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (childInnovation S k q f ω)^2 ∂runLaw M k) ≤ B^2 := by
  let μ := runLaw M k
  let X := childInnovation S k q f
  have hbb : BB f := ⟨hf,B,hb⟩
  have he : μ[X * X | childFiltration M k q] =ᵐ[μ] birthPredictableCov S k (batchIndex k q) f f :=
    condExp_childInnovation_cov S k q hbb hbb
  have hbound (x) : |(f*f) x| ≤ B^2 := by
    simpa only [Pi.mul_apply, ← sq, abs_sq] using
      (sq_le_sq.mpr ((hb x).trans (le_abs_self B)))
  simp_rw [sq (childInnovation S k q f _)]
  calc
    _ = ∫ ω, μ[X * X | childFiltration M k q] ω ∂μ :=
      (integral_condExp ((childFiltration M k).le q)).symm
    _ ≤ ∫ _ω, B^2 ∂μ := by
      apply integral_mono_ae integrable_condExp (integrable_const _)
      filter_upwards [he] with ω hw
      rw [hw]
      unfold birthPredictableCov
      exact (sub_le_self _ (mul_self_nonneg _)).trans
        ((le_abs_self _).trans (abs_prediction_le S k _ _ hbound))
    _ = _ := by simp

private theorem integral_initial_sq_le (k : Width n) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, (centeredRecord S k ω 0 f)^2 ∂runLaw M k) ≤ B^2 := by
  let Z (x : Label n → Point d) := (Real.sqrt (population n) *
    ((∑ i, f (x i)) / population n - ∫ y, f y ∂M.prior))^2
  have h := S.integral_initial_add_birth_sum_sq_le n 0 hf (fun _ => f)
    (fun _ => hf) hb (fun _ => hb)
  simp only [Finset.range_zero, Finset.sum_empty, zero_div, add_zero, Nat.cast_zero, one_mul] at h
  change (∫ ω : NestedSampling.Noise M.toSamplerData n, Z ω.1
    ∂NestedSampling.runLaw M.toSamplerData n) ≤ B^2 at h
  simp only [centeredRecord_zero, runLaw, NestedSampling.runLaw] at h ⊢
  rw [integral_fun_fst Z, probReal_univ, one_smul] at h
  let : SigmaFinite (Measure.infinitePi (fun _ : ℕ => eventLaw M k)) := IsFiniteMeasure.toSigmaFinite _
  rw [integral_fun_fst Z, probReal_univ, one_smul]
  exact h

/-- A common bound B for the initial test and a deterministic triangular
array of innovation tests gives the variance budget (1 + q/N) B² at tick q. -/
theorem integral_initial_add_child_sum_sq_le (k : Width n) (q : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (g : ℕ → Point d → ℝ)
    (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ j x, |g j x| ≤ B) :
    (∫ ω, (centeredRecord S k ω 0 f +
      (∑ j ∈ Finset.range q, childInnovation S k j (g j) ω) / Real.sqrt (population n))^2
      ∂runLaw M k) ≤ (1 + (q : ℝ) / population n) * B^2 := by
  let μ := runLaw M k
  let F := childFiltration M k
  let N := population n
  let a := Real.sqrt N
  let X j := childInnovation S k j (g j)
  let Z (j : ℕ) (ω : Noise M k) := centeredRecord S k ω 0 f +
    (∑ l ∈ Finset.range j, X l ω) / a
  have hN : 0 < N := by unfold N population; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hN
  have ha2 : a^2 = N := Real.sq_sqrt hN.le
  have hX j : MemLp (X j) 2 μ := .of_bound
    (measurable_childInnovation S k j (hg j)).aestronglyMeasurable _
    (ae_of_all _ (abs_childInnovation_le S k j (bg j)))
  have hZ j : Measurable[F j] (Z j) := by
    have hi : Measurable[F j] (fun ω : Noise M k => ω.1) :=
      (comap_measurable (childHistory M k (batchIndex k j) (childSlot k j))).fst.fst
    simp only [Z, centeredRecord_zero]
    exact ((((Finset.measurable_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hi)).div_const
      _).sub_const _).const_mul _).add ((Finset.measurable_sum _ fun l hl =>
        (measurable_childInnovation_succ S k l (hg l)).mono (F.mono (Finset.mem_range.mp hl))
          le_rfl).div_const _)
  have hZ₂ j : MemLp (Z j) 2 μ := by
    let m := ∫ y, f y ∂M.prior
    have hi : MemLp (fun ω => centeredRecord S k ω 0 f) 2 μ := by
      refine .of_bound (measurable_const.mul
        ((measurable_recordMean S k 0 hf).sub measurable_const)).aestronglyMeasurable
        (a * (B + |m|)) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, centeredRecord, abs_mul, abs_of_pos ha]
      refine mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add ?_ ?_)) ha.le
      · simpa using abs_recordMean_le S k ω 0 bf
      · simp [center,m]
    simp only [Z, div_eq_mul_inv]
    exact hi.add
      ((memLp_finsetSum (Finset.range j) fun l _ => hX l).mul_const a⁻¹)
  change (∫ ω, Z q ω ^ 2 ∂μ) ≤ _
  induction q with
  | zero =>
    simpa [Z, μ] using integral_initial_sq_le S k hf bf
  | succ q ih =>
    have hXY := (hZ₂ q).integrable_mul (hX q)
    have hc : μ[Z q * X q | F q] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left (hZ q).stronglyMeasurable
        hXY ((hX q).integrable (by norm_num))).trans ?_
      filter_upwards [condExp_childInnovation S k q ⟨hg q,B,bg q⟩] with ω hw
      exact mul_eq_zero_of_right _ hw
    have hz : (∫ ω, Z q ω * X q ω ∂μ) = 0 :=
      (integral_condExp (f := Z q * X q) (F.le q)).symm.trans
        ((integral_congr_ae hc).trans (by simp))
    have he ω : Z (q+1) ω ^ 2 =
        Z q ω ^ 2 + (2/a) * (Z q ω * X q ω) + (X q ω)^2 / N := by
      simp only [Z, Finset.sum_range_succ, ← ha2]
      field_simp
      ring
    have h₁ := (hZ₂ q).integrable_sq
    have h₂ : Integrable (fun ω => (2/a) * (Z q ω * X q ω)) μ := hXY.const_mul _
    have h₁₂ : Integrable (fun ω => Z q ω ^ 2 + (2/a) * (Z q ω * X q ω)) μ := h₁.add h₂
    simp_rw [he]
    rw [integral_add h₁₂ ((hX q).integrable_sq.div_const N), integral_add h₁ h₂,
      integral_const_mul, hz, mul_zero, add_zero]
    rw [integral_div]
    refine (add_le_add ih (div_le_div_of_nonneg_right
      (integral_childInnovation_sq_le S k q (hg q) (bg q)) hN.le)).trans_eq ?_
    rw [Nat.cast_succ]
    unfold N
    ring

/-- The clock of completed batches visits every slot once at the same test. -/
theorem integral_initial_add_innovation_sum_sq_le (k : Width n) (J : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (g : ℕ → Point d → ℝ)
    (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ j x, |g j x| ≤ B) :
    (∫ ω, (centeredRecord S k ω 0 f +
      (∑ j ∈ Finset.range J, batchInnovation S k j (g j) ω) / Real.sqrt (population n))^2
      ∂runLaw M k) ≤ (1 + J * fraction k) * B^2 := by
  have h := integral_initial_add_child_sum_sq_le S k (J * width k) hf
    (fun q => g (batchIndex k q)) (fun _ => hg _) bf (fun _ => bg _)
  simp only [sum_childIndex k, batchIndex_childIndex, childInnovation_index, Nat.cast_mul,
    mul_div_assoc] at h
  exact h

/-- G2T.52 under the batch row law. Each completed batch uses its own
event time, and the bound is uniform in the row and the terminal time on [0,H]. -/
theorem integral_backwardNoise_sq_le {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (k : Width n) :
    (∫ ω, (backwardNoise S t f k ω)^2 ∂runLaw M k) ≤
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
  let s (j : ℕ) := time k (j+1)
  have hs (j) : 0 ≤ s j := time_nonneg k _
  have h := integral_initial_add_innovation_sum_sq_le S k (completed k t) (hmeas 0 le_rfl)
    (fun j => refreshBackward M S.moves (s j) t f) (fun j => hmeas _ (hs j)) (hbound 0 le_rfl)
    (fun j => hbound _ (hs j))
  have hk := (completed_fraction_le k ht.1).trans ht.2
  apply h.trans ((mul_le_mul_of_nonneg_right (add_le_add_right hk 1) (sq_nonneg B)).trans_eq ?_)
  rw [show 4*H = 2*H + 2*H by ring, Real.exp_add]
  dsimp [B]
  ring

/-- A fixed-row envelope on the full interval for parameter integration at fixed N. -/
theorem abs_backwardNoise_le (k : Width n) (ω : Noise M k)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |backwardNoise S t f k ω| ≤ 2 * Real.sqrt (population n) * (1+H) * (C * Real.exp (2*H)) := by
  let N := population n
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
  have hk : (completed k t : ℝ) * width k ≤ N * H := by
    have h := (completed_fraction_le k ht.1).trans ht.2
    rw [fraction, ← mul_div_assoc, div_le_iff₀ hN, mul_comm H] at h
    exact h
  let η (j : ℕ) := batchInnovation S k j (refreshBackward M S.moves (time k (j+1)) t f) ω
  have hη (j : ℕ) : |η j| ≤ width k * (2*B) := abs_batchInnovation_le S k j (hU (time_nonneg k _)) ω
  have hsum : |∑ j ∈ Finset.range (completed k t), η j| ≤ N * H * (2*B) := by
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

end ParticleReview.Growing
