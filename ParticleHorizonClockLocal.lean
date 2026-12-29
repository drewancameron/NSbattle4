module

public import ParticleScheduledClock
public import ParticleFamilyLimit
public import ParticleJointLaw
import MovingCutTimeModulus

/-! # The current physical clock at convergent deterministic times

The completed log clock is compared on the same realization to a fixed
interpolated unit record. The diagonal family statistic uses exactly the
same completed event count as the clock. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {t : ℝ} {u : ℕ → ℝ}

/-- The log of the inverse current maximum mass, after completed events. -/
def physicalClock (n : ℕ) (ω : Noise M.toSamplerData n) (s : ℝ) :=
  -Real.log (S.currentMass n ω (completed n s))

def physicalClockError (n : ℕ) (ω : Noise M.toSamplerData n) (s : ℝ) :=
  Real.sqrt (population n) * (physicalClock S n ω s - s)

theorem measurable_physicalClock (n : ℕ) (s : ℝ) :
    Measurable (fun ω => physicalClock S n ω s) :=
  (S.measurable_currentMass n _).log.neg

theorem measurable_physicalClockError (n : ℕ) (s : ℝ) :
    Measurable (fun ω => physicalClockError S n ω s) :=
  ((measurable_physicalClock S n s).sub_const _).const_mul _

/-- The covariance of this record is the scheduled clock variance. -/
def clockRecord (M : Model d) (ht : 0 ≤ t) : Report d t :=
  let h := movingCut_test_bound M (measurable_const (a := (1:ℝ))) (fun _ => abs_one.le) (r t)
  .record ⟨t,ht,le_rfl⟩ _ h.1 ⟨1,h.2⟩

section
variable (hrev : S.Reversible) (hu : ∀ n, 0 ≤ u n) (ht : 0 ≤ t) (hl : Tendsto u atTop (𝓝 t))
include hrev hu ht hl

/-- Convergence to a finite time costs no rate relative to the population.
The centering still uses the exact time supplied on each row. -/
theorem clock_local_gap :
    RowL2 M (fun n ω => physicalClockError S n ω (u n) - reportValue S (clockRecord M ht) n ω) := by
  obtain ⟨D,hD⟩ := hl.bddAbove_range
  let H := max D t
  have ht' : t ∈ Icc 0 H := ⟨ht,le_max_right ..⟩
  have hH := ht.trans ht'.2
  let U := fun n => (⟨u n,hu n,(hD (mem_range_self n)).trans (le_max_left ..)⟩ : ClockInterval H)
  let X := fun n ω => reportValue S (clockRecord M (hu n)) n ω
  let Y := reportValue S (clockRecord M ht)
  have hc : UniformRowL2 M H (fun n ω s => physicalClockError S n ω s -
      S.centeredRecord n ω s (cutTest M (r s) (fun _ => 1))) := by
    open AdaptiveRule in
    have he : (fixed S).clockResidual .current = fun n ω s => physicalClockError S n ω s -
        S.centeredRecord n ω s (cutTest M (r s) (fun _ => 1)) := by
      funext n ω s
      simp only [clockResidual,scaledLogClock,AdaptiveRule.cutoffAt,unitCutValue,fixed_currentMass,
        fixed_centeredRecord,physicalClockError,physicalClock]
    rw [← he]
    open AdaptiveRule in
    exact (fixed S).logClockComparison_of_selects (fixedEnvelope S hrev H) (fixed_selects S hrev H)
      hH .current
  have hg : RowL2 M (fun n ω => physicalClockError S n ω (u n) - X n ω) :=
    hc.eval U (fun n => (measurable_physicalClockError S n (u n)).sub
      (measurable_reportValue S (clockRecord M (hu n)) n))
  have hmov : RowL2 M (fun n ω => X n ω - Y n ω) := by
    refine ⟨fun n => (reportValue_memLp_two S hrev (clockRecord M (hu n)) n).sub
      (reportValue_memLp_two S hrev (clockRecord M ht) n),
      tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ => he.trans_le lpNorm_nonneg,?_⟩⟩
    intro ε hε
    let f : Point d → ℝ := fun _ => 1
    have hf : Measurable f := measurable_const
    have bf (x) : |f x| ≤ 1 := abs_one.le
    obtain ⟨δ,hδ,hm⟩ := (eventually_mem_nhdsWithin.and
      (S.movingCut_timeModulus_lpNorm hrev hH hf bf (half_pos hε))).exists
    filter_upwards [Metric.tendsto_nhds.mp hl δ hδ, hm] with n hn hm
    apply lt_of_le_of_lt _ (hm.2.trans_lt (half_lt_self hε))
    apply lpNorm_mono_real hm.1
    intro ω
    rw [Real.norm_eq_abs,← Real.dist_eq]
    exact dist_le_timeModulus (f := S.movingCutRecord n f ω)
      ⟨_,fun s => S.movingCutRecord_bound n hf bf ω s (r s)⟩
      (show dist (U n) (⟨t,ht'⟩ : ClockInterval H) < δ from hn)
  exact (hg.add hmov).congr fun _ _ => sub_add_sub_cancel ..

/-- The fitted and deterministic variances converge to the same limit
along any prescribed convergent sequence of observation times. -/
theorem clock_local_fit :
    Tendsto (fun n => cutVariance S (u n)) atTop (𝓝 (cutVariance S t)) ∧
    RowL2 M (fun n ω => clockFit S n ω (u n) - cutVariance S t) := by
  obtain ⟨D,hD⟩ := hl.bddAbove_range
  let H := max D t
  have ht' : t ∈ Icc 0 H := ⟨ht,le_max_right ..⟩
  have hu' n : u n ∈ Icc 0 H := ⟨hu n,(hD (mem_range_self n)).trans (le_max_left ..)⟩
  have hc : ContinuousOn (cutVariance S) (Icc 0 H) := by
    have he : cutVariance S = fun s => gramTarget S s - (1+s) := by
      ext s
      simp [gramTarget]
    rw [he]
    exact (continuousOn_gramTarget S (familyGramLLN S hrev) H).sub
      (continuousOn_const.add continuousOn_id)
  have hv := (hc t ht').tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hl,Eventually.of_forall hu'⟩)
  have hf := (clockFitConsistency S hrev H (ht.trans ht'.2)).eval
    (fun n => ⟨u n,hu' n⟩) (fun n => (measurable_clockFit S n (u n)).sub_const _)
  have hg : RowL2 M (fun n _ => cutVariance S (u n) - cutVariance S t) := by
    refine ⟨fun _ => memLp_const _,?_⟩
    simpa only [lpNorm_const (by norm_num : (2:ENNReal) ≠ 0) (NeZero.ne _),
      probReal_univ,Real.one_rpow,mul_one,Function.comp_apply,sub_self,norm_zero] using
      (hv.sub_const (cutVariance S t)).norm
  exact ⟨hv,(hf.add hg).congr fun _ _ => sub_add_sub_cancel ..⟩

end
end ParticleReview.Shrinking
