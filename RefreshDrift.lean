module

public import RefreshBracket
public import RefreshGaussianRows
public import DriftCoordinateMoment
import FluidTrim

/-! # Drift measurability, scaling and Gaussian verification of the bracket input -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

theorem refreshProduct_const_mul (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (a : ℝ) (f : Point d → ℝ) (c : ℝ) :
    refreshProduct M Rs a (fun x => c * f x) = fun x => c * refreshProduct M Rs a f x := by
  induction Rs with
  | nil => rfl
  | cons R Rs ih =>
    funext x
    change refreshStep M R a (refreshProduct M Rs a (fun x => c * f x)) x =
      c * refreshStep M R a (refreshProduct M Rs a f) x
    rw [ih, refreshStep, refreshStep, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; split <;> rfl)

namespace RefreshSchedule
variable {M : Model d} (S : RefreshSchedule M)

private theorem measurable_prediction_at_event (n j : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω : Noise M.toSamplerData n => survivorRefreshMean M S.moves
      (S.live n ω j) (ω.2 j).1 f) :=
  measurable_survivorRefreshMean_param M S.moves S.markov_moves (S.measurable_live n j)
    (((measurable_pi_apply j).comp measurable_snd).fst) (f := fun _ => f) (hf.comp measurable_snd)

/-- The time supremum of the drift uses only a finite vector of actual survivor
predictions. In that vector each fixed-time absolute drift is continuous, so their
bounded supremum is lower semicontinuous. This includes the assigned grid endpoint. -/
theorem measurable_sup_recordPredictiveDrift (n : ℕ) {H : ℝ}
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Measurable (supError H (fun ω s => S.recordPredictiveDrift H n ω s f)) := by
  let D := M.toSamplerData
  let N := population n
  let J := ⌈N*H⌉₊
  let i (s : ClockInterval H) : Fin (J+1) := ⟨completed n s,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left s.2.2
      (show 0 ≤ N by dsimp [N,population]; positivity))))⟩
  let p (ω : Noise D n) (k : Fin (J+1)) := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  let d (s : ClockInterval H) (y : Fin (J+1) → ℝ) := if (s:ℝ) = H ∧ N*H = completed n H then 0
    else |Real.sqrt N * (y (i s) - fluidLiveMean M s f)|
  have hcont (s : ClockInterval H) : Continuous (d s) := by
    dsimp only [d]
    split_ifs
    · exact continuous_const
    · exact (continuous_const.mul ((continuous_apply _).sub continuous_const)).abs
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f := fun s => |fluidLiveMean M s f|)
    ((continuous_fluidLiveMean_borel M hf hC).abs.continuousOn (s := Icc 0 H))
  have hbound (y : Fin (J+1) → ℝ) : BddAbove (range fun s : ClockInterval H => d s y) := by
    refine ⟨Real.sqrt N*(‖y‖+|B|),forall_mem_range.mpr fun s => ?_⟩
    dsimp only [d]
    split_ifs
    · positivity
    · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (norm_le_pi_norm y _) ((hB (mem_image_of_mem _ s.2)).trans (le_abs_self B)))
  have hsup := (lowerSemicontinuous_ciSup hbound (fun s => (hcont s).lowerSemicontinuous)).measurable
  have hp : Measurable p := Measurable.of_eval (fun k => S.measurable_prediction_at_event n k hf)
  have he (ω : Noise D n) (s : ClockInterval H) : |S.recordPredictiveDrift H n ω s f| = d s (p ω) := by
    simp only [d,p,i,recordPredictiveDrift,N,D]; split_ifs <;> simp
  change Measurable (fun ω => ⨆ s : ClockInterval H, |S.recordPredictiveDrift H n ω s f|)
  simp_rw [he]
  exact hsup.comp hp

theorem recordPredictiveDrift_const_mul (H : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) (c : ℝ) :
    S.recordPredictiveDrift H n ω t (fun x => c*f x) = c*S.recordPredictiveDrift H n ω t f := by
  simp only [recordPredictiveDrift]
  split_ifs
  · simp
  · simp only [survivorRefreshMean,refreshProduct_const_mul,integral_const_mul,← Finset.mul_sum,
      fluidLiveMean_eq_setIntegral]
    ring
/-- Every physical-time drift value is bounded by the actual time supremum, with
the same endpoint convention. -/
theorem le_sup_recordPredictiveDrift (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) :
    |S.recordPredictiveDrift H n ω t f| ≤ supError H (fun ω s => S.recordPredictiveDrift H n ω s f) ω := by
  apply le_ciSup (f := fun s : ClockInterval H => |S.recordPredictiveDrift H n ω s f|) _ (⟨t,ht⟩ : ClockInterval H)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (f := fun s => |fluidLiveMean M s f|)
    ((continuous_fluidLiveMean_borel M hf hC).abs.continuousOn (s := Icc 0 H))
  have hc := (abs_nonneg _).trans (hC 0)
  refine ⟨Real.sqrt (population n)*(C+|B|),forall_mem_range.mpr fun s => ?_⟩
  rw [recordPredictiveDrift]
  split_ifs
  · rw [abs_zero]; positivity
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (S.abs_survivorRefreshMean_le _ _ hC) ((hB (mem_image_of_mem _ s.2)).trans (le_abs_self B)))) (Real.sqrt_nonneg _)

theorem measurable_recordPredictiveDrift (n : ℕ) (H t : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) : Measurable (fun ω => S.recordPredictiveDrift H n ω t f) := by
  unfold recordPredictiveDrift
  split_ifs
  · exact measurable_const
  · exact ((S.measurable_prediction_at_event n _ hf).sub_const _).const_mul _


variable (M)

/-- The original Gaussian prediction at every cloud and every order. -/
theorem gaussian_survivorRefreshMean {n : ℕ} (X : Label n → Point d) (o : OrderCode n)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    survivorRefreshMean M (gaussian M).moves X o f =
      survivorBirthMean M.toSamplerData X o f := by
  rw [gaussian_moves]
  symm
  simp only [survivorBirthMean, survivorRefreshMean]
  congr 1
  exact Finset.sum_congr rfl fun j _ => walkTest_eq_refreshProduct_gaussian M _ f hf hb _

theorem gaussian_recordPredictiveDrift (H : ℝ) (n : ℕ) (t : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (fun ω => (gaussian M).recordPredictiveDrift H n ω t f) =
      fun ω => NestedSampling.recordPredictiveDrift M H n ω t f := by
  funext ω
  simp only [recordPredictiveDrift, NestedSampling.recordPredictiveDrift, gaussian_live,
    gaussian_survivorRefreshMean M _ _ hf hb]

theorem gaussian_driftBound (H : ℝ) :
    (gaussian M).DriftBound H (driftCoordinateMomentBound M H) := by
  intro n t ht f hf C hb
  rw [gaussian_recordPredictiveDrift M H n t hf hb]
  exact recordPredictiveDrift_moment M n ht hf hb

end RefreshSchedule
end NestedSampling
