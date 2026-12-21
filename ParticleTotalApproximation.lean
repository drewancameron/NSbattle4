module

public import ParticleTotalPhysical

/-! # Completed scheduled totals through a partial final cell

The deterministic error is at most four times the envelope divided by
the square root of the population, uniformly in the endpoint. At each
fixed endpoint the integrated record then replaces the prediction gap.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {g : Point d → ℝ} {C : ℝ}

/-- The width correction and the unfinished part of the final cell. -/
def totalGridError (t : ℝ) (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let k := completed n t
  Real.sqrt (population n) * (widthError S g n ω k -
    (remainingWeight n k - r t) * predictiveGap S g n ω k)

theorem measurable_totalGridError (t : ℝ) (hg : Measurable g) (n : ℕ) :
    Measurable (totalGridError S t g n) := by
  have hp (j : ℕ) : Measurable (fun ω : Noise M.toSamplerData n =>
      survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 g) :=
    measurable_survivorRefreshMean_param M S.moves S.markov_moves (S.measurable_live n j)
      (((measurable_pi_apply j).comp measurable_snd).fst) (f := fun _ => g)
      (hg.comp measurable_snd)
  have hl (j : ℕ) : Measurable (fun ω => S.liveMean n ω j g) :=
    (Finset.measurable_fun_sum _ (fun i _ =>
      hg.comp ((measurable_pi_apply i).comp (S.measurable_live n j)))).div_const _
  have hw (k : ℕ) : Measurable (fun ω => widthError S g n ω k) :=
    Finset.measurable_fun_sum _ (fun j _ =>
      ((hg.comp (S.measurable_deleted n _)).sub (hp j)).const_mul _)
  exact ((hw _).sub (((hp _).sub (hl _)).const_mul _)).const_mul _

theorem abs_totalGridError_le {t : ℝ} (ht : 0 ≤ t) (hb : ∀ x, |g x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    |totalGridError S t g n ω| ≤ 4*C / Real.sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  obtain ⟨hw,hb'⟩ := remainingWeight_sub_r_bounds n ht
  dsimp only [totalGridError]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hx := mul_le_mul hb' (abs_predictiveGap_le S hb n ω (completed n t))
    (abs_nonneg _) (by positivity)
  have hx' : |(remainingWeight n (completed n t) - r t) *
      predictiveGap S g n ω (completed n t)| ≤ 1 / population n * (2*C) := by
    rw [abs_mul, abs_of_nonneg hw]
    exact hx
  refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (abs_widthError_le S hb n ω _) hx')) (Real.sqrt_nonneg _)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

/-- Exact decomposition on the physical row, with innovations at j/N for
1 ≤ j ≤ floor(Nt). The final prediction gap is subtracted on the partial cell. -/
theorem totalAt_decomposition {t : ℝ} (ht : 0 ≤ t) (g : Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    Real.sqrt (population n) * (totalAt S t g n ω - ∫ x, g x ∂M.prior) =
      S.generalDrivingNoise t g (fun s x => r s * g x) n ω +
      Real.sqrt (population n) * (∫ s in 0..t, r s * predictiveGap S g n ω (completed n s)) +
      totalGridError S t g n ω := by
  have hN : 0 < population n := by unfold population; positivity
  have hs (a : ℝ) : Real.sqrt (population n) * (a / population n) =
      a / Real.sqrt (population n) := by
    field_simp
    rw [Real.sq_sqrt hN.le, mul_comm]
  rw [show totalAt S t g n ω = gridTotal S g n ω (completed n t) from rfl,
    gridTotal_eq_prediction, (weighted_integral_completed_step n (predictiveGap S g n ω) ht).2]
  dsimp only [RefreshSchedule.generalDrivingNoise, totalGridError]
  simp only [mul_sub, mul_add, hs]
  ring

theorem totalGridError_rowL2 {t : ℝ} (ht : 0 ≤ t)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    RowL2 M (totalGridError S t g) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hC := (abs_nonneg _).trans (hb 0)
  refine ⟨fun n => .of_bound (measurable_totalGridError S t hg n).aestronglyMeasurable _
    (ae_of_all _ (abs_totalGridError_le S ht hb n)), ?_⟩
  apply squeeze_zero (fun _ => lpNorm_nonneg) _
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop (4*C))
  intro n
  exact (lpNorm_mono_real (memLp_const _) (abs_totalGridError_le S ht hb n)).trans_eq
    (by simp [Real.norm_eq_abs, abs_of_nonneg hC, abs_of_nonneg (Real.sqrt_nonneg _)])

theorem totalPhysical_rowL2 (hrev : S.Reversible) {t : ℝ} (ht : 0 ≤ t)
    (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    RowL2 M (fun n ω => Real.sqrt (population n) *
      (totalAt S t g n ω - ∫ x, g x ∂M.prior) -
      (S.generalDrivingNoise t g (fun s x => r s * g x) n ω +
        ∫ s in Ioo 0 t, r s * S.centeredRecord n ω s (totalForcing S g s))) := by
  apply ((totalGridError_rowL2 S ht hg hb).add (predictiveGap_rowL2 S hrev ht hg hb)).congr
  intro n ω
  rw [totalAt_decomposition S ht g]
  ring

end ParticleReview
