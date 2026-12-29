module

public import ParticleConullPathHit
public import ParticleLevelPath

/-! # Measurable crossings of the strict target ranks

The maximum rank on a supplied target stream can lie outside the unit
interval. Clipping the logarithmic clock handles such streams and retains
the strict convention at ties and at the last level. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*} [MeasurableSpace E]
    (P : Presentation S E) {B : ℝ}

private def switchTime (hB : 0 ≤ B) (q : ℝ) : ClockInterval B :=
  if q < r B then ⟨0,le_rfl,hB⟩ else projIcc 0 B hB (-Real.log q)

private theorem measurable_switchTime (hB : 0 ≤ B) : Measurable (switchTime hB) :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (continuous_projIcc.measurable.comp Real.measurable_log.neg)

private theorem lt_switchTime_iff (hB : 0 ≤ B) (t : ClockInterval B) (q : ℝ) :
    t < switchTime hB q ↔ q < r t ∧ r B ≤ q := by
  by_cases hq : q < r B
  · simp only [switchTime, ite_eq_left hq, hq.not_ge, and_false, iff_false]
    exact not_lt.mpr t.2.1
  have hp := (Real.exp_pos _).trans_le (le_of_not_gt hq : r B ≤ q)
  have hu : -Real.log q ≤ B := by
    have h := Real.log_le_log (Real.exp_pos _) (le_of_not_gt hq : r B ≤ q)
    rw [Real.log_exp] at h
    linarith
  rw [switchTime, ite_eq_right hq, and_iff_left (le_of_not_gt hq)]
  change (t : ℝ) < max 0 (min B (-Real.log q)) ↔ _
  rw [min_eq_right hu, lt_max_iff, or_iff_right t.2.1.not_gt,
    r, ← Real.log_lt_log_iff hp (Real.exp_pos _), Real.log_exp]
  constructor <;> intro h <;> linarith

private theorem lt_level_switch_iff (H : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (ζ : TargetNoise M E n) (t : ClockInterval B) (j : Fin (completed n H)) :
    t < switchTime hB (P.targetCurrentMass n ζ j) ↔
      P.targetHit H t n ζ ≤ j.val ∧ j.val < P.targetHit H B n ζ := by
  rw [← not_lt, P.lt_targetHit_iff, P.lt_targetHit_iff, lt_switchTime_iff]
  simp only [j.isLt, true_and, not_le]

/-- One clock per event suffices even for repeated failures at identical ranks. -/
theorem finiteJumpExpansion_targetHit (H : ℝ) (hB : 0 ≤ B) (n : ℕ)
    (z : ℕ → TargetNoise M E n → Fin a → ℝ) (hz : ∀ k, Measurable (z k))
    (p : LimitPaths B (Fin a)) :
    finiteJumpExpansion (fun ζ (t : ClockInterval B) => z (P.targetHit H t n ζ) ζ - p t) := by
  let K := completed n H
  let J := P.targetHit H B n
  let C : (Fin a → ℝ) → LimitPaths B (Fin a) := ContinuousMap.const _
  have hC : Measurable C := ContinuousMap.continuous_const'.measurable
  have hJ : Measurable (fun ζ => z (J ζ) ζ) :=
    (measurable_from_prod_countable_left
      (f := fun q : TargetNoise M E n × ℕ => z q.2 q.1) hz).comp
        (measurable_id.prodMk (P.measurable_targetHit H B n))
  refine ⟨Fin K, inferInstance, fun ζ => C (z (J ζ) ζ) - p,
    fun i ζ => C (z i ζ - z (i.val + 1) ζ),
    fun i ζ => switchTime hB (P.targetCurrentMass n ζ i),
    (hC.comp hJ).sub_const _, fun i => hC.comp ((hz _).sub (hz _)),
    fun i => (measurable_switchTime hB).comp (P.measurable_targetCurrentMass n _), ?_⟩
  intro ζ t
  let k := P.targetHit H t n ζ
  have hJle : J ζ ≤ K := P.targetHit_le H B n ζ
  have hk : k ≤ J ζ := by
    by_contra! hk
    obtain ⟨hi,hq⟩ := (P.lt_targetHit_iff H t n ζ (J ζ)).mp hk
    exact (lt_irrefl (J ζ)) ((P.lt_targetHit_iff H B n ζ (J ζ)).mpr
      ⟨hi,(Real.exp_le_exp.mpr (neg_le_neg t.2.2)).trans hq⟩)
  change z k ζ - p t = z (J ζ) ζ - p t +
    ∑ i : Fin K, if t < switchTime hB (P.targetCurrentMass n ζ i)
      then z i ζ - z (i.val + 1) ζ else 0
  have hfilter : (Finset.range K).filter (fun i => k ≤ i ∧ i < J ζ) = Finset.Ico k (J ζ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  simp only [P.lt_level_switch_iff H hB n ζ t]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if k ≤ i ∧ i < J ζ then z i ζ - z (i + 1) ζ else 0),
    ← Finset.sum_filter, hfilter, Finset.sum_Ico_eq_sub _ hk,
    Finset.sum_range_sub' (fun i => z i ζ), Finset.sum_range_sub' (fun i => z i ζ)]
  abel

end ParticleReview.Conull.Presentation
