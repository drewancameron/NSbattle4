module

public import ParticleGrowingPolygon
public import ParticleGrowingChildInnovation
public import TimeMomentTightness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Increments of the innovation polygon at arbitrary batch widths

G3.47–48. Reveal children in order, repeating the weight of a batch
for each slot. The sum of weights gains a width factor controlled by
the logarithmic step times the population. This gives one fourth-moment
bound across all widths. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem weighted_child_moments (k : Width n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    let Ysum := fun ω => ∑ j ∈ Finset.range l, a j * childInnovation S k j f ω
    let A := ∑ j ∈ Finset.range l, a j
    Integrable (fun ω => Ysum ω ^ 4) (runLaw M k) ∧
    (∫ ω, Ysum ω ^ 2 ∂runLaw M k) ≤ A * (2*B)^2 ∧
    (∫ ω, Ysum ω ^ 4 ∂runLaw M k) ≤ 4 * A^2 * (2*B)^4 := by
  let μ := runLaw M k
  let F := childFiltration M k
  let X := fun l => childInnovation S k l f
  let Ysum := fun (l : ℕ) (ω : Noise M k) => ∑ j ∈ Finset.range l, a j * X j ω
  let A := fun l => ∑ j ∈ Finset.range l, a j
  have hm l : Measurable[F l] (Ysum l) :=
    Finset.measurable_fun_sum _ fun j hj => measurable_const.mul
      ((measurable_childInnovation_succ S k j hf).mono
        (F.mono (Finset.mem_range.mp hj)) le_rfl)
  have hbound (l p : ℕ) (ω) : ‖Ysum l ω ^ p‖ ≤ (A l * (2*B))^p := by
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold Ysum A
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ha j).1, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_childInnovation_le S k j hb ω) (ha j).1
  have hi (l p : ℕ) : Integrable (fun ω => Ysum l ω ^ p) μ :=
    Integrable.of_bound (((hm l).mono (F.le l) le_rfl).pow_const p).aestronglyMeasurable _
      (ae_of_all _ (hbound l p))
  have cross (l p : ℕ) : Integrable (fun ω => Ysum l ω ^ p * X l ω) μ ∧
      (∫ ω, Ysum l ω ^ p * X l ω ∂μ) = 0 := by
    let Y := fun ω => Ysum l ω ^ p
    have hY : Measurable[F l] Y := (hm l).pow_const p
    have hX : Integrable (X l) μ := integrable_innovation S k _ _ ⟨hf,B,hb⟩
    have hYX : Integrable (Y * X l) μ :=
      hX.bdd_mul (hY.mono (F.le l) le_rfl).aestronglyMeasurable (ae_of_all _ (hbound l p))
    refine ⟨hYX, ?_⟩
    have hz : μ[Y * X l | F l] =ᵐ[μ] 0 := by
      refine (condExp_mul_of_stronglyMeasurable_left hY.stronglyMeasurable hYX hX).trans ?_
      filter_upwards [condExp_childInnovation S k l ⟨hf,B,hb⟩] with ω hω
      exact mul_eq_zero_of_right _ hω
    exact (integral_condExp (F.le l) (f := Y * X l)).symm.trans
      ((integral_congr_ae hz).trans (by simp))
  refine ⟨hi l 4, ?_⟩
  change (∫ ω, Ysum l ω ^ 2 ∂μ) ≤ A l * (2*B)^2 ∧
    (∫ ω, Ysum l ω ^ 4 ∂μ) ≤ 4 * (A l)^2 * (2*B)^4
  induction l with
  | zero => simp [Ysum,A]
  | succ l ih =>
    have hS ω : Ysum (l+1) ω = Ysum l ω + a l * X l ω := Finset.sum_range_succ _ _
    have hA : A (l+1) = A l + a l := Finset.sum_range_succ _ _
    have ha0 := (ha l).1
    have hy ω : (a l * X l ω)^2 ≤ a l * (2*B)^2 := by
      rw [mul_pow]
      apply mul_le_mul (by nlinarith [(ha l).2]) _ (sq_nonneg _) ha0
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_childInnovation_le S k l hb ω) 2
    have iadd {u v : Noise M k → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) :
        Integrable (fun ω => u ω + v ω) μ := hu.add hv
    constructor
    · calc
        _ ≤ ∫ ω, Ysum l ω ^ 2 + (2*a l) * (Ysum l ω ^ 1 * X l ω) + a l * (2*B)^2 ∂μ := by
          apply integral_mono (hi _ _) ((iadd (hi l 2) ((cross l 1).1.const_mul _)).add (integrable_const _))
          intro ω
          simp only [Pi.add_apply,hS]
          linarith [hy ω]
        _ ≤ _ := by
          rw [integral_add (iadd (hi l 2) ((cross l 1).1.const_mul _)) (integrable_const _),
            integral_add (hi l 2) ((cross l 1).1.const_mul _), integral_const_mul, (cross l 1).2,
            integral_const,probReal_univ,one_smul,hA]
          linarith [ih.1]
    · calc
        _ ≤ ∫ ω, Ysum l ω ^ 4 + (4*a l) * (Ysum l ω ^ 3 * X l ω) +
            (8*(a l * (2*B)^2)) * Ysum l ω ^ 2 + 3*(a l * (2*B)^2)^2 ∂μ := by
          apply integral_mono (hi _ _) ((iadd (iadd (hi l 4) ((cross l 3).1.const_mul _))
            ((hi l 2).const_mul _)).add (integrable_const _))
          intro ω
          simp only [Pi.add_apply,hS]
          linarith only [sq_nonneg (Ysum l ω * (a l * X l ω) - (a l * X l ω)^2),
            mul_le_mul_of_nonneg_left (hy ω) (sq_nonneg (Ysum l ω)),
            pow_le_pow_left₀ (sq_nonneg _) (hy ω) 2]
        _ ≤ _ := by
          rw [integral_add (iadd (iadd (hi l 4) ((cross l 3).1.const_mul _))
              ((hi l 2).const_mul _)) (integrable_const _),
            integral_add (iadd (hi l 4) ((cross l 3).1.const_mul _)) ((hi l 2).const_mul _),
            integral_add (hi l 4) ((cross l 3).1.const_mul _), integral_const_mul, (cross l 3).2,
            integral_const_mul,integral_const,probReal_univ,one_smul,hA]
          linarith only [ih.2, mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 8*(a l * (2*B)^2) by positivity),
            sq_nonneg (a l * (2*B)^2)]

theorem weighted_innovation_moments (k : Width n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    let Ysum := fun ω => ∑ j ∈ Finset.range l, a j * batchInnovation S k j f ω
    let A := (width k : ℝ) * ∑ j ∈ Finset.range l, a j
    Integrable (fun ω => Ysum ω ^ 4) (runLaw M k) ∧
    (∫ ω, Ysum ω ^ 2 ∂runLaw M k) ≤ A * (2*B)^2 ∧
    (∫ ω, Ysum ω ^ 4 ∂runLaw M k) ≤ 4 * A^2 * (2*B)^4 := by
  intro Ysum A
  have he ω : (∑ q ∈ Finset.range (l * width k),
      a (batchIndex k q) * childInnovation S k q f ω) = Ysum ω := by
    rw [sum_childIndex k]
    simp only [batchIndex_childIndex,childInnovation_index,← Finset.mul_sum]
    rfl
  have hw : (∑ q ∈ Finset.range (l * width k), a (batchIndex k q)) = A := by
    rw [sum_childIndex k]
    simp [batchIndex_childIndex,Slot,width,nsmul_eq_mul,A,Finset.mul_sum]
  simpa only [he,hw] using weighted_child_moments S k hf hb (fun q => a (batchIndex k q))
    (fun q => ha _) (l * width k)

private theorem increment_ordered (k : Width n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {s t : ClockInterval H} (hst : s ≤ t) :
    let W := fixedInnovationPath S k (H := H) f
    Integrable (fun ω => (W ω t - W ω s)^4) (runLaw M k) ∧
      (∫ ω, (W ω t - W ω s)^4 ∂runLaw M k) ≤ 4*(2*B)^4 * ((t:ℝ)-s)^2 := by
  intro W
  have hN : 0 < population n := by unfold population; positivity
  let l := completed k H + 1
  let a j := cellWeight k t j - cellWeight k s j
  have ha j : a j ∈ Icc (0:ℝ) 1 := cellWeight_sub_mem k j hst
  let Y ω := ∑ j ∈ Finset.range l, a j * batchInnovation S k j f ω
  have he : (fun ω => (W ω t - W ω s)^4) =
      fun ω => Y ω ^ 4 / (population n)^2 := by
    funext ω
    have hh : W ω t - W ω s = Y ω / sqrt (population n) := by
      simp only [Y,a,sub_mul,Finset.sum_sub_distrib,sub_div]
      rfl
    rw [hh,div_pow,show (4:ℕ) = 2*2 from rfl, pow_mul (sqrt _), sq_sqrt hN.le]
  obtain ⟨hi,_,hm⟩ := weighted_innovation_moments S k hf hb a ha l
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans ?_
  have hsum : (∑ j ∈ Finset.range l, a j) = ((t:ℝ)-s) / step k :=
    sum_cellWeight_sub k s.2.1 t.2.1 (Nat.lt_succ_of_le (completed_mono k s.2.2))
      (Nat.lt_succ_of_le (completed_mono k t.2.2))
  have hstep : (width k : ℝ) ≤ step k * population n := (div_le_iff₀ hN).mp (fraction_le_step k)
  have hp := step_pos k
  rw [hsum]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hstep 2)
    (show 0 ≤ ((t:ℝ)-s)^2 * B^4 by positivity)]

theorem fixedInnovationPath_increment (k : Width n)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (t s : ClockInterval H) :
    let W := fixedInnovationPath S k (H := H) f
    Integrable (fun ω => (W ω t - W ω s)^4) (runLaw M k) ∧
      (∫ ω, (W ω t - W ω s)^4 ∂runLaw M k) ≤ 4*(2*B)^4 * ((t:ℝ)-s)^2 := by
  intro W
  rcases le_total s t with h | h
  · exact increment_ordered S k hf hb h
  · have h4 (x y : ℝ) : (x-y)^4 = (y-x)^4 := by ring
    simp_rw [fun ω => h4 (W ω t) (W ω s),sub_sq_comm (t:ℝ) s]
    exact increment_ordered S k hf hb h

theorem isTightMeasureSet_fixedInnovationPath (K : ∀ n, Width n) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    IsTightMeasureSet (range fun n =>
      (runLaw M (K n)).map (fixedInnovationPath S (K n) (H := H) f)) :=
  letI : ∀ n, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  isTightMeasureSet_of_fourth_increments hH (fun n => runLaw M (K n))
    (fun n => fixedInnovationPath S (K n) f)
    (fun n => measurable_fixedInnovationPath S (K n) hf)
    (fun n ω => fixedInnovationPath_zero S (K n) f ω hH)
    (B := 4*(2*B)^4) (by positivity) (fun n => fixedInnovationPath_increment S (K n) hf hb)

end ParticleReview.Growing
