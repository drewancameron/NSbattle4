module

public import ParticleLevel
public import RecordCutJumpData
public import StepObservationPaths

/-! # Measurable paths of the four capped strict reports

The finite-clock argument of G5.24 applies here to deletion thresholds.
At level b start with the statistic at the last level B, then telescope
back over exactly the failures at B that have already cleared at b. All
ties use the same strict comparison, including at the endpoint B. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {B : ℝ}

/-- Deletion j+1 is counted at the final level but not at the current level
exactly while its switch is on. Points inside the final cut never switch. -/
theorem lt_level_clock_iff (H : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval B) (j : Fin (completed n H)) :
    t < recordShellClock M hB (S.deleted n ω (j.val+1)) ↔
      hit S H t n ω ≤ j.val ∧ j.val < hit S H B n ω := by
  rw [← not_lt,lt_hit_iff,lt_hit_iff,← S.mass_deleted_succ]
  have hc := cutTest_eq_final_add_clock M hB t (fun _ => 1) (S.deleted n ω (j.val+1))
  simp only [cutTest] at hc
  simp only [j.isLt,true_and, not_le]
  split_ifs at hc <;> norm_num at hc <;> grind

/-- Any vector of measurable event-index statistics, including the actual
fallback at the cap, admits one vector clock expansion after centring. -/
theorem finiteJumpExpansion_hit (H : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (z : ℕ → Noise M.toSamplerData n → Fin a → ℝ) (hz : ∀ k, Measurable (z k))
    (p : LimitPaths B (Fin a)) :
    finiteJumpExpansion (fun ω (t : ClockInterval B) => z (hit S H t n ω) ω - p t) := by
  let K := completed n H
  let J := hit S H B n
  let C : (Fin a → ℝ) → LimitPaths B (Fin a) := ContinuousMap.const _
  have hC : Measurable C := ContinuousMap.continuous_const'.measurable
  have hJ : Measurable (fun ω => z (J ω) ω) := by
    exact (measurable_from_prod_countable_left
      (f := fun q : Noise M.toSamplerData n × ℕ => z q.2 q.1) hz).comp
        (measurable_id.prodMk (measurable_hit S H B n))
  refine ⟨Fin K, inferInstance, fun ω => C (z (J ω) ω) - p,
    fun i ω => C (z i ω - z (i.val + 1) ω),
    fun i ω => recordShellClock M hB (S.deleted n ω (i.val+1)),
    (hC.comp hJ).sub_const _, fun i => hC.comp ((hz _).sub (hz _)),
    fun i => (measurable_recordShellClock M hB).comp (S.measurable_deleted n _), ?_⟩
  intro ω t
  let k := hit S H t n ω
  have hJle : J ω ≤ K := hit_le S H B n ω
  have hk : k ≤ J ω := by
    by_contra! hk
    obtain ⟨hi,hq⟩ := (lt_hit_iff S H t n ω (J ω)).mp hk
    exact (lt_irrefl (J ω)) ((lt_hit_iff S H B n ω (J ω)).mpr
      ⟨hi,(Real.exp_le_exp.mpr (neg_le_neg t.2.2)).trans hq⟩)
  change z k ω - p t = z (J ω) ω - p t +
    ∑ i : Fin K, if t < recordShellClock M hB (S.deleted n ω (i.val+1))
      then z i ω - z (i.val + 1) ω else 0
  have hfilter : (Finset.range K).filter (fun i => k ≤ i ∧ i < J ω) = Finset.Ico k (J ω) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  simp only [lt_level_clock_iff S H hB n ω t]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if k ≤ i ∧ i < J ω then z i ω - z (i + 1) ω else 0),
    ← Finset.sum_filter, hfilter, Finset.sum_Ico_eq_sub _ hk,
    Finset.sum_range_sub' (fun i => z i ω), Finset.sum_range_sub' (fun i => z i ω)]
  abel

variable (F : Fin a → LevelTest d) (H : ℝ)

/-- Each coordinate uses the same post-clearance cloud even when the
vector contains repeats or the clearance index equals the cap. -/
theorem finiteJumpExpansion_level (hB : 0 ≤ B) (n : ℕ) :
    finiteJumpExpansion (fun (ω : Noise M.toSamplerData n) (t : ClockInterval B) =>
      levelValue S F H n ω t) := by
  let z := fun (k : ℕ) (ω : Noise M.toSamplerData n) (i : Fin a) =>
    let p := (1 - 1 / population n)^k
    let l := S.liveMean n ω k (F i).mark
    Real.sqrt (population n) * (if (F i).kind = 0 then k / population n
      else if (F i).kind = 1 then p else if (F i).kind = 2 then l else p * l)
  have hz (k : ℕ) : Measurable (z k) := by
    apply Measurable.of_eval
    intro i
    have hl := measurable_scheduled_liveMean S (F i).measurable n k
    dsimp only [z]
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact hl.const_mul _
    · exact (hl.const_mul _).const_mul _
  let p : LimitPaths B (Fin a) :=
    ⟨fun t i => Real.sqrt (population n) * hitCentre M t (F i).mark (F i).kind,
      continuous_pi fun i => continuous_const.mul
        ((continuous_levelCentre M (F i)).comp continuous_subtype_val)⟩
  convert finiteJumpExpansion_hit S H hB n z hz p using 1
  funext ω t i
  rw [levelValue, mul_sub]
  rfl

def levelRawPath (hB : 0 ≤ B) (n : ℕ) : Noise M.toSamplerData n → DPath B (Fin a) :=
  (finiteJumpExpansion_level S F H hB n).path

@[simp] theorem levelRawPath_apply (hB : 0 ≤ B) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval B) :
    (levelRawPath S F H hB n ω).val t = levelValue S F H n ω t := rfl

theorem measurable_levelRawPath (hB : 0 ≤ B) (n : ℕ) :
    Measurable (levelRawPath S F H hB n) :=
  (finiteJumpExpansion_level S F H hB n).measurable_path hB

end ParticleReview
