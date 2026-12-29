module

public import ParticleBatchPolygon
public import ParticleBatchBernstein
public import TimeMomentTightness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Increments of the paired innovation polygon

G3.47–48. Each batch contributes its own paired innovation with a weight
in [0,1]. The weight is the fraction of the logarithmic cell between the
two observation times. The fourth moment is uniform on the entire row. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem weighted_innovation_moments (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    let Ysum := fun ω => ∑ j ∈ Finset.range k, a j * innovation S n j f ω
    let A := ∑ j ∈ Finset.range k, a j
    Integrable (fun ω => Ysum ω ^ 4) (runLaw M n) ∧
    (∫ ω, Ysum ω ^ 2 ∂runLaw M n) ≤ A * (4*B)^2 ∧
    (∫ ω, Ysum ω ^ 4 ∂runLaw M n) ≤ 4 * A^2 * (4*B)^4 := by
  let μ := runLaw M n
  let F := historyFiltration M n
  let X := fun k => innovation S n k f
  let Ysum := fun (k : ℕ) (ω : Noise M n) => ∑ j ∈ Finset.range k, a j * X j ω
  let A := fun k => ∑ j ∈ Finset.range k, a j
  have hm k : Measurable[F k] (Ysum k) :=
    Finset.measurable_fun_sum _ fun j hj => measurable_const.mul
      ((measurable_innovation_succ S n j hf).mono
        (F.mono (Finset.mem_range.mp hj)) le_rfl)
  have hbound (k p : ℕ) (ω) : ‖Ysum k ω ^ p‖ ≤ (A k * (4*B))^p := by
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold Ysum A
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha j).1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_innovation_le S n j hb ω) (ha j).1
  have hi (k p : ℕ) : Integrable (fun ω => Ysum k ω ^ p) μ :=
    Integrable.of_bound (((hm k).mono (F.le k) le_rfl).pow_const p).aestronglyMeasurable _
      (ae_of_all _ (hbound k p))
  have cross (k p : ℕ) : Integrable (fun ω => Ysum k ω ^ p * X k ω) μ ∧
      (∫ ω, Ysum k ω ^ p * X k ω ∂μ) = 0 := by
    let Y := fun ω => Ysum k ω ^ p
    have hY : Measurable[F k] Y := (hm k).pow_const p
    have hX : Integrable (X k) μ := integrable_innovation S n k ⟨hf,B,hb⟩
    have hYX : Integrable (Y * X k) μ :=
      hX.bdd_mul (hY.mono (F.le k) le_rfl).aestronglyMeasurable (ae_of_all _ (hbound k p))
    refine ⟨hYX, ?_⟩
    have hz : μ[Y * X k | F k] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left hY.stronglyMeasurable hYX hX).trans ?_
      filter_upwards [condExp_innovation S n k ⟨hf,B,hb⟩] with ω hω
      exact mul_eq_zero_of_right _ hω
    exact (integral_condExp (F.le k) (f := Y * X k)).symm.trans
      ((integral_congr_ae hz).trans (by simp))
  refine ⟨hi k 4, ?_⟩
  change (∫ ω, Ysum k ω ^ 2 ∂μ) ≤ A k * (4*B)^2 ∧
    (∫ ω, Ysum k ω ^ 4 ∂μ) ≤ 4 * (A k)^2 * (4*B)^4
  induction k with
  | zero => simp [Ysum,A]
  | succ k ih =>
    have hS ω : Ysum (k+1) ω = Ysum k ω + a k * X k ω := Finset.sum_range_succ _ _
    have hA : A (k+1) = A k + a k := Finset.sum_range_succ _ _
    have ha0 := (ha k).1
    have hy ω : (a k * X k ω)^2 ≤ a k * (4*B)^2 := by
      rw [mul_pow]
      apply mul_le_mul (by nlinarith [(ha k).2]) _ (sq_nonneg _) ha0
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_innovation_le S n k hb ω) 2
    have iadd {u v : Noise M n → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
        Integrable (fun ω => u ω + v ω) μ := hu.add hv
    constructor
    · calc
        _ ≤ ∫ ω, Ysum k ω ^ 2 + (2*a k) * (Ysum k ω ^ 1 * X k ω) + a k * (4*B)^2 ∂μ := by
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
            (8*(a k * (4*B)^2)) * Ysum k ω ^ 2 + 3*(a k * (4*B)^2)^2 ∂μ := by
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
          linarith only [ih.2, mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 8*(a k * (4*B)^2) by positivity),
            sq_nonneg (a k * (4*B)^2)]

/-- Interpolated innovation, excluding initialization. -/
def fixedInnovationPath (n : ℕ) (f : Point d → ℝ) (ω : Noise M n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => (∑ j ∈ Finset.range (completed n H + 1), cellWeight n t j *
      innovation S n j f ω) / sqrt (population (n+1)), by unfold cellWeight; fun_prop⟩

theorem measurable_fixedInnovationPath (n : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fixedInnovationPath S n (H := H) f) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
    ((measurable_innovation_succ S n j hf).mono ((historyFiltration M n).le _) le_rfl)).div_const _

theorem fixedInnovationPath_zero (n : ℕ) (f : Point d → ℝ) (ω : Noise M n) (hH : 0 ≤ H) :
    fixedInnovationPath S n f ω (⟨0,le_rfl,hH⟩ : ClockInterval H) = 0 := by
  simp [fixedInnovationPath,cellWeight]

private theorem increment_ordered (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {s t : ClockInterval H} (hst : s ≤ t) :
    let W := fixedInnovationPath S n (H := H) f
    Integrable (fun ω => (W ω t - W ω s)^4) (runLaw M n) ∧
      (∫ ω, (W ω t - W ω s)^4 ∂runLaw M n) ≤ (4*B)^4 * ((t:ℝ)-s)^2 := by
  intro W
  have hN : 0 < population (n+1) := by unfold population; positivity
  let k := completed n H + 1
  let a j := cellWeight n t j - cellWeight n s j
  have ha j : a j ∈ Icc (0:ℝ) 1 := cellWeight_sub_mem n j hst
  let Y ω := ∑ j ∈ Finset.range k, a j * innovation S n j f ω
  have he : (fun ω => (W ω t - W ω s)^4) =
      fun ω => Y ω ^ 4 / (population (n+1))^2 := by
    funext ω
    have hh : W ω t - W ω s = Y ω / sqrt (population (n+1)) := by
      simp only [Y,a,sub_mul,Finset.sum_sub_distrib,sub_div]
      rfl
    rw [hh,div_pow,show (4:ℕ) = 2*2 from rfl, pow_mul (sqrt _), sq_sqrt hN.le]
  obtain ⟨hi,_,hm⟩ := weighted_innovation_moments S n hf hb a ha k
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans ?_
  have hsum : (∑ j ∈ Finset.range k, a j) = ((t:ℝ)-s) / step n :=
    sum_cellWeight_sub n s.2.1 t.2.1 (Nat.lt_succ_of_le (completed_mono n s.2.2))
      (Nat.lt_succ_of_le (completed_mono n t.2.2))
  have hstep : 2 ≤ step n * population (n+1) := (div_le_iff₀ hN).mp (fraction_le_step n)
  have hp := step_pos n
  rw [hsum]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hstep 2)
    (show 0 ≤ ((t:ℝ)-s)^2 * B^4 by positivity)]

theorem fixedInnovationPath_increment (n : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (t s : ClockInterval H) :
    let W := fixedInnovationPath S n (H := H) f
    Integrable (fun ω => (W ω t - W ω s)^4) (runLaw M n) ∧
      (∫ ω, (W ω t - W ω s)^4 ∂runLaw M n) ≤ (4*B)^4 * ((t:ℝ)-s)^2 := by
  intro W
  rcases le_total s t with h | h
  · exact increment_ordered S n hf hb h
  · have h4 (x y : ℝ) : (x-y)^4 = (y-x)^4 := by ring
    simp_rw [fun ω => h4 (W ω t) (W ω s),sub_sq_comm (t:ℝ) s]
    exact increment_ordered S n hf hb h

theorem isTightMeasureSet_fixedInnovationPath (hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n => (runLaw M n).map (fixedInnovationPath S n (H := H) f)) :=
  letI : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  isTightMeasureSet_of_fourth_increments hH (runLaw M) (fun n => fixedInnovationPath S n f)
    (fun n => measurable_fixedInnovationPath S n hf)
    (fun n ω => fixedInnovationPath_zero S n f ω hH)
    (B := (4*B)^4) (by positivity) (fun n => fixedInnovationPath_increment S n hf hb)

end ParticleReview.Batch
