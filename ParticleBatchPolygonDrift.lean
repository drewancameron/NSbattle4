module

public import ParticleBatchPolygonIncrement
public import ParticleBatchPolygonMoment
import all DriftPathTightness

/-! # The initial value and interpolated drift for a two-death row

G3.36 and G3.48. Between mesh points the slope of the drift is the
predictive drift times p/Δ. This ratio is at most one. A common row
majorant controls both its Lipschitz constant and the initial value. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
open scoped NNReal ENNReal
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem centeredRecord_increment (n : ℕ) (ω : Noise M n) (j : ℕ) (f : Point d → ℝ) :
    centeredRecord S n ω (j+1) f - centeredRecord S n ω j f =
      innovation S n j f ω / Real.sqrt (population (n+1)) +
        fraction n * predictiveDrift S n ω j f := by
  simp only [centeredRecord_eq_source_add_drift, sourceNumerator, Finset.sum_range_succ]
  ring

def driftPath (n : ℕ) (f : Point d → ℝ) (ω : Noise M n) : C(ClockInterval H, ℝ) :=
  fixedRecordPath S n f ω - fixedInnovationPath S n f ω

theorem measurable_driftPath (n : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (driftPath S n (H := H) f) :=
  (measurable_fixedRecordPath S n hf).sub (measurable_fixedInnovationPath S n hf)

theorem driftPath_eq (n : ℕ) (f : Point d → ℝ) (ω : Noise M n) (t : ClockInterval H) :
    driftPath S n f ω t = centeredRecord S n ω 0 f +
      fraction n * ∑ j ∈ Finset.range (completed n H + 1),
        cellWeight n t j * predictiveDrift S n ω j f := by
  change polygon S n ω t f - _ = _
  rw [polygon_eq_sum S n ω t.2.1 (Nat.lt_succ_of_le (completed_mono n t.2.2))]
  simp only [centeredRecord_increment, mul_add, Finset.sum_add_distrib, ← mul_div_assoc,
    ← Finset.sum_div, mul_left_comm (cellWeight _ _ _) (fraction _), ← Finset.mul_sum,
    fixedInnovationPath, ContinuousMap.coe_mk]
  ring

theorem driftPath_lipschitz (n : ℕ) (f : Point d → ℝ) (ω : Noise M n) {R : ℝ≥0}
    (hb : ∀ j, time n j ≤ H → |predictiveDrift S n ω j f| ≤ R) :
    LipschitzWith R (driftPath S n (H := H) f ω) := by
  have h (s t : ClockInterval H) (hst : s ≤ t) :
      dist (driftPath S n f ω t) (driftPath S n f ω s) ≤ R * dist t s := by
    rw [driftPath_eq, driftPath_eq, dist_add_left, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      ← mul_sub, abs_mul, abs_of_pos (fraction_pos n), ← Finset.sum_sub_distrib,
      abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hst))]
    let k := completed n H + 1
    let a j := cellWeight n t j - cellWeight n s j
    calc
      _ ≤ fraction n * (∑ j ∈ Finset.range k, a j * R) := by
        apply mul_le_mul_of_nonneg_left _ (fraction_pos n).le
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply Finset.sum_le_sum
        intro j hj
        have ht : time n j ≤ H :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (step_pos n).le).trans
            (time_completed_le n (s.2.1.trans s.2.2))
        have ha : 0 ≤ a j := (cellWeight_sub_mem n j (show (s:ℝ) ≤ t from hst)).1
        rw [← sub_mul,abs_mul,abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hb j ht) ha
      _ ≤ step n * (∑ j ∈ Finset.range k, a j * R) :=
        mul_le_mul_of_nonneg_right (fraction_le_step n) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (cellWeight_sub_mem n j (show (s:ℝ) ≤ t from hst)).1 R.coe_nonneg)
      _ = _ := by
        have he : (∑ j ∈ Finset.range k, a j) = ((t:ℝ)-s) / step n :=
          sum_cellWeight_sub n s.2.1 t.2.1 (Nat.lt_succ_of_le (completed_mono n s.2.2))
            (Nat.lt_succ_of_le (completed_mono n t.2.2))
        rw [← Finset.sum_mul, he, ← mul_assoc, mul_div_cancel₀ _ (step_pos n).ne', mul_comm]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rcases le_total s t with hst | hts
  · exact h s t hst
  · rw [dist_comm,dist_comm t]
    exact h t s hts

theorem isTightMeasureSet_driftPath_unit (hrev : S.Reversible) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    IsTightMeasureSet (range fun n => (runLaw M n).map (driftPath S n (H := H) f)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,_,hδ,hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hd := ENNReal.ofReal_pos.mp hδ
  obtain ⟨C,hC,h⟩ := fluctuations_bound S hrev 1 (by decide) hH
  obtain ⟨r,hr⟩ := exists_gt (C/δ)
  have hr0 := (div_nonneg hC hd.le).trans_lt hr
  let R : ℝ≥0 := ⟨r,hr0.le⟩
  obtain ⟨K,hK,hin⟩ := compact_drift_family hH R
  refine ⟨K,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨Z,hn,hm,hl,hz⟩ := h n hf hb
  rw [Nat.cast_one] at hm hl
  have htail : runLaw M n {ω | r ≤ Z ω} ≤ ε := by
    rw [← ofReal_measureReal]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hδε.le
    apply le_of_mul_le_mul_left _ hr0
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) (hm.integrable le_rfl) r).trans
    rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hl
    exact (integral_mono_ae (hm.integrable le_rfl)
      (hm.integrable le_rfl).norm (ae_of_all _ fun x => le_abs_self _)).trans
      (hl.trans ((div_lt_iff₀ hd).mp hr).le)
  rw [Measure.map_apply (measurable_driftPath S n hf) hK.isClosed.measurableSet.compl]
  refine (measure_mono ?_).trans htail
  intro ω hω
  by_contra! h'
  have hR : Z ω ≤ R := (lt_of_not_ge h').le
  apply hω
  apply hin _ (driftPath_lipschitz S n f ω (R := R) (fun j hj => (hz ω j hj).2.2.trans hR))
  have hi := (hz ω 0 (by simpa [time] using hH)).1.trans hR
  rw [driftPath_eq]
  simpa [cellWeight] using hi

end ParticleReview.Batch
