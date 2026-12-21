module

public import ParticleJointLaw
import all ParticleJoint
import MovingCutTimeModulus

/-! # Covariance entries of the joint limit

The two coefficients of an A1 row multiply the unit cut and the marked
cut at the prescribed level. Bilinearity follows from the mixed moment
limits for deterministic records. This also identifies both cross terms
when a signed marked total shares the same run with a threshold report.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- The covariance of any two report coordinates. -/
def reportEntry (q z : Report d H) : ℝ :=
  generalDrivingCov M q.time (reportCurve S q 0) (reportCurve S q)
    z.time (reportCurve S z 0) (reportCurve S z)

theorem reportCov_apply (Q : Fin p → Report d H) (i j : Fin p) :
    reportCov S Q i j = reportEntry S (Q i) (Q j) := rfl

theorem reportEntry_comm (q z : Report d H) :
    reportEntry S q z = reportEntry S z q :=
  generalDrivingCov_comm M _ _ _ _ _ _

namespace Report

/-- For a threshold slot, the signed record test of A1. For an ordinary
record this is its mark. -/
def signedTest (M : Model d) (q : Report d H) : Point d → ℝ :=
  match q.kind with
  | .threshold i => hitTest M q.time q.mark i
  | _ => q.mark

private theorem ordinary_curve (q : Report d H) (hq : q.kind ≠ .total) :
    reportCurve S q = fun s => refreshBackward M S.moves s q.time (q.signedTest M) := by
  funext s
  unfold reportCurve signedTest
  cases e : q.kind with
  | record => rfl
  | threshold => rfl
  | total => exact (hq e).elim

/-- Coefficients in the order (unit cut, marked cut). The identity
row leaves an ordinary record or total unchanged in its second slot. -/
def coefficients (M : Model d) (q : Report d H) : ℝ × ℝ :=
  match q.kind with
  | .threshold i =>
      if i = 0 then (-1,0)
      else if i = 1 then (r q.time,0)
      else if i = 2 then (-fluidLiveMean M q.time q.mark,1)
      else (0,r q.time)
  | _ => (0,1)

/-- First input of the A1 row at a level. -/
def unitCut (M : Model d) (q : Report d H) : Report d H :=
  let h := movingCut_test_bound M (measurable_const (a := (1:ℝ))) (fun _ => le_rfl) (r q.time)
  Report.record q.time _ h.1 ⟨_,h.2⟩

/-- Second input of the A1 row, or the original record or total. -/
def markedInput (M : Model d) (q : Report d H) : Report d H :=
  match q.kind with
  | .threshold _ =>
    let h := movingCut_test_bound M q.measurable q.bounded.choose_spec (r q.time)
    Report.record q.time _ h.1 ⟨_,h.2⟩
  | _ => q

private def reduced (M : Model d) (q : Report d H) : Report d H :=
  match q.kind with
  | .threshold i =>
    let h := hitTest_regular M q.time q.measurable q.bounded.choose_spec i
    Report.record q.time _ h.1 h.2
  | _ => q

private theorem reduced_entry (q z : Report d H) :
    reportEntry S (q.reduced M) z = reportEntry S q z := by
  unfold reportEntry
  have ht : (q.reduced M).time = q.time := by unfold reduced; cases q.kind <;> rfl
  have hc : reportCurve S (q.reduced M) = reportCurve S q := by
    funext s
    cases hk : q.kind <;> simp [reduced, hk, reportCurve, Report.record]
  rw [ht,hc]

private theorem reduced_value (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    reportValue S (q.reduced M) n ω =
      (q.coefficients M).1 * reportValue S (q.unitCut M) n ω +
      (q.coefficients M).2 * reportValue S (q.markedInput M) n ω := by
  unfold reduced coefficients markedInput
  cases q.kind with
  | record | total => simp
  | threshold i =>
    obtain ⟨hu,bu⟩ := movingCut_test_bound M (measurable_const (a := (1:ℝ)))
      (fun _ => le_rfl) (r q.time)
    obtain ⟨hz,bz⟩ := movingCut_test_bound M q.measurable q.bounded.choose_spec (r q.time)
    let m := fluidLiveMean M q.time q.mark
    have hmu (x) : |m * cutTest M (r q.time) (fun _ => 1) x| ≤ |m| * |1| :=
      (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (bu x) (abs_nonneg _))
    have hsub := S.centeredRecord_sub_bounded n ω q.time.2.1 hz (hu.const_mul m) bz hmu
    unfold m at hsub
    have hn (g : Point d → ℝ) :
        S.centeredRecord n ω q.time (fun x => -g x) = - S.centeredRecord n ω q.time g := by
      simpa using S.centeredRecord_mul n ω q.time g (-1)
    fin_cases i <;>
      simp [reportValue, unitCut, Report.record, hitTest, hsub, S.centeredRecord_mul, hn]
    ring

end Report

/-- Ordinary records and thresholds have the scheduled record covariance
at their own observation times and signed tests. -/
theorem reportCov_record_threshold (Q : Fin p → Report d H) (i j : Fin p)
    (hi : (Q i).kind ≠ .total) (hj : (Q j).kind ≠ .total) :
    reportCov S Q i j = refreshXiCov M S.moves (Q i).time ((Q i).signedTest M)
      (Q j).time ((Q j).signedTest M) := by
  rw [reportCov_apply, reportEntry, Report.ordinary_curve S _ hi, Report.ordinary_curve S _ hj]
  rfl

theorem reportEntry_expand_left (hrev : S.Reversible) (q z : Report d H) :
    reportEntry S q z =
      (q.coefficients M).1 * reportEntry S (q.unitCut M) z +
      (q.coefficients M).2 * reportEntry S (q.markedInput M) z := by
  rw [← Report.reduced_entry S q z]
  apply tendsto_nhds_unique (reportValue_second_moment S hrev (q.reduced M) z)
  have h := ((reportValue_second_moment S hrev (q.unitCut M) z).const_mul (q.coefficients M).1).add
    ((reportValue_second_moment S hrev (q.markedInput M) z).const_mul (q.coefficients M).2)
  apply h.congr
  intro n
  have hZ := reportValue_memLp_two S hrev z n
  have hX := (reportValue_memLp_two S hrev (q.unitCut M) n).integrable_mul hZ
  have hY := (reportValue_memLp_two S hrev (q.markedInput M) n).integrable_mul hZ
  simp only [Report.reduced_value, add_mul, mul_assoc]
  simp only [Pi.mul_def] at hX hY
  rw [integral_add (hX.const_mul _) (hY.const_mul _), integral_const_mul, integral_const_mul]

theorem reportEntry_expand_right (hrev : S.Reversible) (q z : Report d H) :
    reportEntry S q z =
      (z.coefficients M).1 * reportEntry S q (z.unitCut M) +
      (z.coefficients M).2 * reportEntry S q (z.markedInput M) := by
  rw [reportEntry_comm S q z, reportEntry_expand_left S hrev z q,
    reportEntry_comm S _ q, reportEntry_comm S (z.markedInput M) q]

/-- Both covariance slots are transformed by the same four A1 rows.
This includes the cross block with arbitrary completed marked totals. -/
theorem reportCov_bilinear (hrev : S.Reversible) (Q : Fin p → Report d H) (i j : Fin p) :
    let q := Q i
    let z := Q j
    let a := q.coefficients M
    let b := z.coefficients M
    reportCov S Q i j =
      a.1 * b.1 * reportEntry S (q.unitCut M) (z.unitCut M) +
      a.1 * b.2 * reportEntry S (q.unitCut M) (z.markedInput M) +
      a.2 * b.1 * reportEntry S (q.markedInput M) (z.unitCut M) +
      a.2 * b.2 * reportEntry S (q.markedInput M) (z.markedInput M) := by
  intro q z a b
  rw [reportCov_apply, reportEntry_expand_left S hrev,
    reportEntry_expand_right S hrev (q.unitCut M), reportEntry_expand_right S hrev (q.markedInput M)]
  unfold a b q z
  ring

/-- For two clearing times the two minus signs cancel. Both cuts are
uncorrected unit tests, with no marked contribution even for different marks. -/
theorem reportCov_time_time (hrev : S.Reversible) (Q : Fin p → Report d H) (i j : Fin p)
    (hi : (Q i).kind = .threshold 0) (hj : (Q j).kind = .threshold 0) :
    reportCov S Q i j = refreshXiCov M S.moves (Q i).time
      (cutTest M (r (Q i).time) (fun _ => 1)) (Q j).time
      (cutTest M (r (Q j).time) (fun _ => 1)) := by
  rw [reportCov_bilinear S hrev Q i j]
  simp [Report.coefficients,hi,hj]
  rfl

end ParticleReview
