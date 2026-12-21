module

public import RefreshRecursion
import InnovationTimeMoment

/-! # Time increments of interpolated birth innovations (G3.47–48)

We use a direct fourth moment estimate in place of the passage through step paths.
Birth index j in the martingale is event j+1, with a deterministic weight in [0,1]
equal to the fraction of its time cell covered by the increment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Physical innovation on completed events or the interpolated clock. -/
def scaledBirthInnovation (n : ℕ) (raw : Bool) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  if raw then S.birthNoiseSum n f (completed n t) ω / sqrt (population n)
  else sqrt (population n) * S.birthNoiseAt n f t ω

private theorem weighted_birth_moments (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    let Ysum := fun ω => ∑ j ∈ Finset.range k, a j * S.birthInnovation n j f ω
    let A := ∑ j ∈ Finset.range k, a j
    Integrable (fun ω => Ysum ω ^ 4) (runLaw M.toSamplerData n) ∧
    (∫ ω, Ysum ω ^ 2 ∂runLaw M.toSamplerData n) ≤ A * (2*B)^2 ∧
    (∫ ω, Ysum ω ^ 4 ∂runLaw M.toSamplerData n) ≤ 4 * A^2 * (2*B)^4 := by
  let μ := runLaw M.toSamplerData n
  let F := completedFiltration M.toSamplerData n
  let X := fun k => S.birthInnovation n k f
  let Ysum := fun (k : ℕ) (ω : Noise M.toSamplerData n) => ∑ j ∈ Finset.range k, a j * X j ω
  let A := fun k => ∑ j ∈ Finset.range k, a j
  have hm k : Measurable[F k] (Ysum k) :=
    Finset.measurable_fun_sum _ fun j hj => measurable_const.mul
      ((S.measurable_birthInnovation_completed n j f hf ⟨B,hb⟩).mono
        (F.mono (Finset.mem_range.mp hj)) le_rfl)
  have hbound (k p : ℕ) (ω) : ‖Ysum k ω ^ p‖ ≤ (A k * (2*B))^p := by
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold Ysum A
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha j).1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (S.abs_birthInnovation_le n j f hb ω) (ha j).1
  have hi (k p : ℕ) : Integrable (fun ω => Ysum k ω ^ p) μ :=
    Integrable.of_bound (((hm k).mono (F.le k) le_rfl).pow_const p).aestronglyMeasurable _
      (ae_of_all _ (hbound k p))
  have cross (k p : ℕ) : Integrable (fun ω => Ysum k ω ^ p * X k ω) μ ∧
      (∫ ω, Ysum k ω ^ p * X k ω ∂μ) = 0 := by
    let Y := fun ω => Ysum k ω ^ p
    have hY : Measurable[F k] Y := (hm k).pow_const p
    have hX : Integrable (X k) μ := S.integrable_birthInnovation n k f hf ⟨B,hb⟩
    have hYX : Integrable (Y * X k) μ :=
      hX.bdd_mul (hY.mono (F.le k) le_rfl).aestronglyMeasurable (ae_of_all _ (hbound k p))
    refine ⟨hYX, ?_⟩
    have hz : μ[Y * X k | F k] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left hY.stronglyMeasurable hYX hX).trans ?_
      filter_upwards [S.condExp_birthInnovation_completed n k f hf ⟨B,hb⟩] with ω hω
      exact mul_eq_zero_of_right _ hω
    exact (integral_condExp (F.le k) (f := Y * X k)).symm.trans
      ((integral_congr_ae hz).trans (by simp))
  refine ⟨hi k 4, ?_⟩
  change (∫ ω, Ysum k ω ^ 2 ∂μ) ≤ A k * (2*B)^2 ∧
    (∫ ω, Ysum k ω ^ 4 ∂μ) ≤ 4 * (A k)^2 * (2*B)^4
  induction k with
  | zero => simp [Ysum,A]
  | succ k ih =>
    have hS ω : Ysum (k+1) ω = Ysum k ω + a k * X k ω := Finset.sum_range_succ _ _
    have hA : A (k+1) = A k + a k := Finset.sum_range_succ _ _
    have ha0 := (ha k).1
    have hy ω : (a k * X k ω)^2 ≤ a k * (2*B)^2 := by
      rw [mul_pow]
      apply mul_le_mul (by nlinarith [(ha k).2]) _ (sq_nonneg _) ha0
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (S.abs_birthInnovation_le n k f hb ω) 2
    have iadd {u v : Noise M.toSamplerData n → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
        Integrable (fun ω => u ω + v ω) μ := hu.add hv
    constructor
    · calc
        _ ≤ ∫ ω, Ysum k ω ^ 2 + (2*a k) * (Ysum k ω ^ 1 * X k ω) + a k * (2*B)^2 ∂μ := by
          apply integral_mono (hi _ _) ((iadd (hi k 2) ((cross k 1).1.const_mul _)).add (integrable_const _))
          intro ω
          simp only [Pi.add_apply,hS]
          linarith [hy ω]
        _ ≤ _ := by
          rw [integral_add (iadd (hi k 2) ((cross k 1).1.const_mul _)) (integrable_const _),
            integral_add (hi k 2) ((cross k 1).1.const_mul _), integral_const_mul, (cross k 1).2,
            integral_const,probReal_univ,one_smul,hA]
          linarith [ih.1]
    · calc
        _ ≤ ∫ ω, Ysum k ω ^ 4 + (4*a k) * (Ysum k ω ^ 3 * X k ω) +
            (8*(a k * (2*B)^2)) * Ysum k ω ^ 2 + 3*(a k * (2*B)^2)^2 ∂μ := by
          apply integral_mono (hi _ _) ((iadd (iadd (hi k 4) ((cross k 3).1.const_mul _))
            ((hi k 2).const_mul _)).add (integrable_const _))
          intro ω
          simp only [Pi.add_apply,hS]
          linarith only [sq_nonneg (Ysum k ω * (a k * X k ω) - (a k * X k ω)^2),
            mul_le_mul_of_nonneg_left (hy ω) (sq_nonneg (Ysum k ω)),
            pow_le_pow_left₀ (sq_nonneg _) (hy ω) 2]
        _ ≤ _ := by
          rw [integral_add (iadd (iadd (hi k 4) ((cross k 3).1.const_mul _))
              ((hi k 2).const_mul _)) (integrable_const _),
            integral_add (iadd (hi k 4) ((cross k 3).1.const_mul _)) ((hi k 2).const_mul _),
            integral_add (hi k 4) ((cross k 3).1.const_mul _), integral_const_mul, (cross k 3).2,
            integral_const_mul,integral_const,probReal_univ,one_smul,hA]
          linarith only [ih.2, mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 8*(a k * (2*B)^2) by positivity),
            sq_nonneg (a k * (2*B)^2)]

private theorem innovation_time_moment_ordered (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    let Y := fun ω => (S.scaledBirthInnovation n false f ω t -
      S.scaledBirthInnovation n false f ω s)^4
    Integrable Y (runLaw M.toSamplerData n) ∧ (∫ ω, Y ω ∂runLaw M.toSamplerData n) ≤ 64 * B^4 * (t-s)^2 := by
  have hN : 0 < population n := by unfold population; positivity
  let k := completed n t + 1
  have ht' : completed n t < k := Nat.lt_succ_self _
  have hs' : completed n s < k :=
    lt_of_le_of_lt (Nat.floor_mono (mul_le_mul_of_nonneg_left hst hN.le)) ht'
  let a := fun j => cellPart n t j - cellPart n s j
  have ha j : a j ∈ Icc (0 : ℝ) 1 := by
    have h : population n * s ≤ population n * t := mul_le_mul_of_nonneg_left hst hN.le
    exact ⟨sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (by linarith))),
      sub_le_self _ (le_min zero_le_one (le_max_left _ _)) |>.trans (min_le_left _ _)⟩
  have hA : (∑ j ∈ Finset.range k, a j) = population n * (t-s) := by
    have h u (hu : 0 ≤ u) (hk : completed n u < k) :
        (∑ j ∈ Finset.range k, cellPart n u j) = population n * u := by
      simpa using sum_cellPart n hu hk (fun _ => 1)
    simp only [a,Finset.sum_sub_distrib,h t (hs.trans hst) ht',h s hs hs',mul_sub]
  let Ysum := fun ω => ∑ j ∈ Finset.range k, a j * S.birthInnovation n j f ω
  have he : (fun ω => (S.scaledBirthInnovation n false f ω t -
      S.scaledBirthInnovation n false f ω s)^4) =
      fun ω => (1/(population n)^2) * Ysum ω ^ 4 := by
    funext ω
    have hc : (sqrt (population n) / population n)^4 = 1/(population n)^2 := by
      rw [show (4 : ℕ) = 2*2 by decide,pow_mul,div_pow,sq_sqrt hN.le]
      field_simp
    rw [← hc,← mul_pow]
    congr 1
    simp only [Ysum,a,sub_mul,Finset.sum_sub_distrib,sum_cellPart n (hs.trans hst) ht',
      sum_cellPart n hs hs',scaledBirthInnovation,Bool.false_eq_true,ite_false,birthNoiseAt,birthNoiseSum]
    ring
  obtain ⟨hi,_,hm⟩ := S.weighted_birth_moments n hf hb a ha k
  dsimp only
  rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [hA]
  apply le_of_eq
  field_simp
  ring

private theorem innovation_time_moment (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let Y := fun ω => (S.scaledBirthInnovation n false f ω t -
      S.scaledBirthInnovation n false f ω s)^4
    Integrable Y (runLaw M.toSamplerData n) ∧ (∫ ω, Y ω ∂runLaw M.toSamplerData n) ≤ 64 * B^4 * (t-s)^2 := by
  rcases le_total s t with h | h
  · exact S.innovation_time_moment_ordered n hf hb hs h
  · have h4 (x y : ℝ) : (x-y)^4 = (y-x)^4 := by ring
    dsimp only
    simp_rw [fun ω => h4 (S.scaledBirthInnovation n false f ω t)
      (S.scaledBirthInnovation n false f ω s),sub_sq_comm t s]
    exact S.innovation_time_moment_ordered n hf hb ht h

theorem integrable_scaledBirthInnovation_sub_pow_four (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun ω => (S.scaledBirthInnovation n false f ω t -
      S.scaledBirthInnovation n false f ω s)^4) (runLaw M.toSamplerData n) :=
  (S.innovation_time_moment n hf hb ht hs).1

/-- Uniform fourth moment of interpolated innovation increments under the physical row laws.
The envelope is arbitrary and there is no separation requirement on the times. -/
theorem integral_scaledBirthInnovation_sub_pow_four_le (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∫ ω, (S.scaledBirthInnovation n false f ω t -
      S.scaledBirthInnovation n false f ω s)^4 ∂runLaw M.toSamplerData n) ≤ 64 * B^4 * (t-s)^2 :=
  (S.innovation_time_moment n hf hb ht hs).2

end NestedSampling.RefreshSchedule
