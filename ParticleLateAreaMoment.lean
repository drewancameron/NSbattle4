module

public import ParticleLateArea
public import ParticleLateBound
import RefreshCutoffMoments
import SimplexL2

/-! # A small coefficient for the cumulative cutoff error

Averaging over strict indicators costs the length of the interval.
If the full cloud has yet to enter that interval, its remaining
volume is charged to the error of one further deterministic indicator.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem mismatch_bounds (n j k : ℕ) (a : ℝ) (ω : Noise M.toSamplerData n) :
    mismatch S n j k a ω ∈ Icc 0 1 := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos ..).le (abs_nonneg _)
  · have hw : remainingWeight n j ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    apply le_trans _ ((eventWeight_Ico_le n j k).trans hw)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (eventWeight_succ_pos ..).le
    unfold side
    split_ifs <;> norm_num

theorem mismatch_measurable (n j k : ℕ) :
    Measurable (Function.uncurry (mismatch S n j k)) := by
  unfold Function.uncurry mismatch
  apply Finset.measurable_fun_sum
  intro i _
  have hm : Measurable fun z : ℝ × Noise M.toSamplerData n =>
      side (S.currentMass n z.2 i) z.1 :=
    Measurable.ite (measurableSet_lt ((S.measurable_currentMass n i).comp measurable_snd)
      measurable_fst) measurable_const measurable_const
  have hv : Measurable fun z : ℝ × Noise M.toSamplerData n =>
      side (remainingWeight n i) z.1 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const measurable_const
  exact (continuous_abs.measurable.comp (hm.sub hv)).const_mul _

variable {S} {n : ℕ} {A η : ℝ}

theorem TotalControl.area (h : TotalControl S n A)
    (hη : η ∈ Icc (0:ℝ) 1) (j k : ℕ) :
    L2Cap (runLaw M.toSamplerData n)
      (fun ω => ∫ a in Ioc 0 η, mismatch S n j k a ω) (η * (A + 2/population n)) := by
  let μ := runLaw M.toSamplerData n
  let ν := volume.restrict (Ioc 0 η)
  let F := mismatch S n j k
  have hm := mismatch_measurable S n j k
  have hb (a ω) : |F a ω| ≤ 1 :=
    (abs_of_nonneg (mismatch_bounds S n j k a ω).1).trans_le (mismatch_bounds S n j k a ω).2
  have hν : ν.real univ = η := by
    simp [ν,Measure.real, Real.volume_Ioc,hη.1]
  let Y := fun ω => ∫ a, F a ω ∂ν
  have hy : MemLp Y 2 μ := by
    apply MemLp.of_bound (hm.stronglyMeasurable.integral_prod_left (μ := ν)).aestronglyMeasurable
      (1 * ν.real univ)
    exact ae_of_all _ fun ω => norm_integral_le_of_norm_le_const (ae_of_all _ fun a => hb a ω)
  refine ⟨Y,hy,(lpNorm_integral_le_integral_lpNorm ν μ F hm hb).trans ?_,fun _ => le_rfl⟩
  let c := 2 / population n
  have hc : 0 ≤ c := by unfold c population; positivity
  have hl : ∀ᵐ a ∂ν, lpNorm (F a) 2 μ ≤ A + c := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := η))]
      with a hat
    apply ((h.rank ⟨hat.1.le,hat.2.trans hη.2⟩ k).add (L2Cap.const μ hc)).lp
    intro ω
    rw [abs_of_nonneg (mismatch_bounds S n j k a ω).1]
    exact mismatch_le S n j k a ω
  apply (integral_mono_ae (integrable_lpNorm_two_section ν μ F hm hb) (integrable_const _) hl).trans
  rw [integral_const,hν,smul_eq_mul]

def rankCost (S : RefreshSchedule M) (n j k : ℕ) (ω : Noise M.toSamplerData n) :=
  ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) *
    |S.currentMass n ω i - remainingWeight n i|

theorem TotalControl.rankCost (h : TotalControl S n A)
    (hη : η ∈ Icc (0:ℝ) 1) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2) :
    L2Cap (runLaw M.toSamplerData n) (Shrinking.rankCost S n j k)
      (η * (A + 2/population n) + η * A) := by
  have h0 := hη.1
  have hv' : 2 * remainingWeight n j ≤ η :=
    hv.trans (by nlinarith [hη.2])
  apply ((h.area hη j k).add ((h.rank hη k).mul h0)).upper
  intro ω
  have hp : 0 ≤ ∫ a in Ioc 0 η, mismatch S n j k a ω :=
    integral_nonneg fun a => (mismatch_bounds S n j k a ω).1
  have hr := mul_nonneg h0 (abs_nonneg (gridTotal S (rankMark M η) n ω k - η))
  by_cases hjk : j < k
  · rcases le_or_gt (S.currentMass n ω j) η with hq|hq
    · exact (rank_area_le S n j k ω hq (by linarith)).trans (le_add_of_nonneg_right hr)
    have hu := rankMark_before S hq.le hjk
    have hw : remainingWeight n (j+1) ≤ remainingWeight n j :=
      sub_nonneg.mp (eventWeight_succ_pos n j).le
    apply le_trans _ (le_add_of_nonneg_left hp)
    apply le_trans _ (show remainingWeight n j ≤ η *
        |gridTotal S (rankMark M η) n ω k - η| from by
      have hu' : η/2 ≤ |gridTotal S (rankMark M η) n ω k - η| := by
        linarith [neg_le_abs (gridTotal S (rankMark M η) n ω k - η)]
      nlinarith [mul_le_mul_of_nonneg_left hu' h0])
    apply le_trans _ (eventWeight_Ico_le n j k)
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_of_le_one_right (eventWeight_succ_pos ..).le
    have hv0 : 0 ≤ remainingWeight n i := (Real.exp_pos _).le
    have hv1 : remainingWeight n i ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
    exact abs_sub_le_iff.mpr ⟨by linarith [(S.currentMass_bounds n ω i).2],
      by linarith [(S.currentMass_bounds n ω i).1]⟩
  · simp only [Shrinking.rankCost,Finset.Ico_eq_empty_of_le (not_lt.mp hjk),Finset.sum_empty]
    exact add_nonneg hp hr

end ParticleReview.Shrinking
