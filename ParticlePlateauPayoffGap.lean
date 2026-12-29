module

public import ParticlePlateauPayoffTotal
public import ParticleClearance
public import ParticleTotalModulus

/-! # From a completed strict-cut total to product survival

The target identity applies to the original schedule via its identity
presentation. Off the exceptional set the two weights differ by at most
H/N. The fourth-order failure bound controls the whole root-scale error
on a miss. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Plateau
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem cut_total_at_success (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (hs : S.currentMass n ω (completed n H) < r b) :
    totalAt S H (cutTest M (r b) (fun _ => 1)) n ω = remainingWeight n (hit S H b n ω) := by
  let P : RankPresentation S (Point d) := {
    encode := id
    measurable_encode := measurable_id
    likelihood := fun x => 1 - M.mass x
    measurable_likelihood := measurable_const.sub M.measurable_mass
    nonneg := fun x => sub_nonneg.mpr (M.mass_lt_one x).le
    order := fun _ _ => sub_lt_sub_iff_left _
    draw := S.draw
    measurable_draw := S.measurable_draw
    intertwine := fun _ _ _ => rfl }
  have ht : P.targetHitSuccess H b n (P.inputs n ω) = true := by
    rw [P.targetHitSuccess_inputs, hitSuccess, decide_eq_true_iff]
    exact hs
  have h := P.targetTotalAt_strict_cut H b n (P.inputs n ω) ht
  simpa only [P.targetTotalAt_inputs, P.targetHit_inputs, Function.comp_def, P.mass_encode,
    cutTest] using! h

/-- Compare on the same physical row. This includes success at event zero,
success at the cap and the actual contribution of a miss. -/
theorem cut_survival_gap (hrev : S.Reversible) {H b : ℝ} (hb : b ∈ Ico 0 H) :
    RowL2 M (fun n ω => Real.sqrt (population n) *
      (totalAt S H (cutTest M (r b) (fun _ => 1)) n ω - survival S H b n ω)) := by
  let f := cutTest M (r b) (fun _ => 1)
  let X (n : ℕ) (ω : Noise M.toSamplerData n) := Real.sqrt (population n) *
      (totalAt S H f n ω - survival S H b n ω)
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      measurable_const measurable_const
  have bf (x) : |f x| ≤ 1 := by unfold f cutTest; split <;> simp
  have hx (n ω) : |X n ω| ≤ Real.sqrt (population n) * 2 := by
    have hp : survival S H b n ω ∈ Icc (0:ℝ) 1 := hitProduct_bounds n _
    unfold X
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [show (2:ℝ) = 1 + 1 by norm_num]
    exact (abs_sub _ _).trans (add_le_add (abs_gridTotal S bf n ω (completed n H))
      ((abs_of_nonneg hp.1).trans_le hp.2))
  have hm (n) : MemLp (X n) 2 (runLaw M.toSamplerData n) := by
    have hs : Measurable (survival S H b n) :=
      (measurable_of_countable (fun k : ℕ => (1 - 1 / population n)^k)).comp
        (measurable_hit S H b n)
    exact MemLp.of_bound (((measurable_totalAt S H hf n).sub hs).const_mul _).aestronglyMeasurable
      _ (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hx n ω))
  obtain ⟨C,_,hC⟩ := hit_failure_bound S hrev hb.1 hb.2 4 (by decide)
  have hi (n) : (∫ ω, (X n ω)^2 ∂runLaw M.toSamplerData n) ≤ (H^2 + 4*C) / population n := by
    let N := population n
    let A := {ω | r b ≤ S.currentMass n ω (completed n H)}
    have hN : 0 < N := by unfold N population; positivity
    have hA : MeasurableSet A :=
      measurableSet_le measurable_const (S.measurable_currentMass n (completed n H))
    have he (ω) : (X n ω)^2 ≤ H^2/N + A.indicator (fun _ => 4*N) ω := by
      by_cases ha : ω ∈ A
      · rw [indicator_of_mem ha]
        apply le_add_of_nonneg_of_le (by positivity)
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hx n ω) _).trans_eq ?_
        rw [mul_pow, Real.sq_sqrt hN.le]
        ring
      rw [indicator_of_notMem ha, add_zero]
      have hs : S.currentMass n ω (completed n H) < r b := lt_of_not_ge ha
      have hp : |survival S H b n ω - remainingWeight n (hit S H b n ω)| ≤ H/N := by
        rw [show remainingWeight n (hit S H b n ω) = r (hitTime S H b n ω) by
          simp [remainingWeight, r, hitTime, population, neg_div]]
        exact (hitProduct_sub_r n _).trans (div_le_div_of_nonneg_right
          (hitTime_mem S (hb.1.trans hb.2.le) b n ω).2 hN.le)
      unfold X f
      rw [cut_total_at_success S H b n ω hs, mul_pow, Real.sq_sqrt hN.le,
        ← sq_abs, abs_sub_comm]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hp 2) hN.le).trans_eq ?_
      field_simp
    apply (integral_mono (hm n).integrable_sq
      ((integrable_const _).add ((integrable_const _).indicator hA)) he).trans
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
      integral_const, probReal_univ, one_smul, integral_indicator hA, setIntegral_const,
      smul_eq_mul, add_div]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right (hC n)
      (by positivity : 0 ≤ 4 * N)).trans_eq ?_)
    rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hN.le]
    change C / N^2 * (4*N) = 4*C/N
    field_simp
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hl := squeeze_zero (fun n => integral_nonneg (μ := runLaw M.toSamplerData n)
    (fun ω => sq_nonneg (X n ω))) hi (hN.const_div_atTop _)
  refine ⟨hm, ?_⟩
  have hs := hl.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr
  intro n
  change _ = lpNorm (X n) 2 (runLaw M.toSamplerData n)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (hm n).aestronglyMeasurable]
  norm_num [← Real.sqrt_eq_rpow, ← one_div, Real.norm_eq_abs]

end ParticleReview.Plateau
