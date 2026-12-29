module

public import ParticleHorizonFrozen
public import RefreshGaussianRows
public import CenteredRecordRecursion
import RecordTightness

/-! # Inverting the strict count from a deterministic right endpoint

At time s ≥ b the centered unit record is at most its value at b. If its
value already certifies clearance, the count has grown at slope one
since the first strict hit. Thus the entire inversion error equals a
single deterministic-time increment, with no modulus over random times.
The fractional birth is retained throughout. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Moderate
variable {d : ℕ} (M : Model d) {b s H : ℝ}

theorem hit_mark (b : ℝ) :
    Measurable (cutTest M (r b) (fun _ => 1)) ∧
      ∀ x, |cutTest M (r b) (fun _ => 1) x| ≤ 1 :=
  movingCut_test_bound M measurable_const (fun _ => abs_one.le) _

private theorem fluid_right (hb : 0 ≤ b) (hs : b ≤ s) :
    fluidRecordMean M s (cutTest M (r b) (fun _ => 1)) = 1 + (s-b) := by
  obtain ⟨hg,bg⟩ := hit_mark M b
  have h := Shrinking.fluidRecord_increment_of_cut hb le_rfl hs hg bg
    (c := 1) (fun _ hx => ite_eq_left hx)
  rw [fluidRecordMean_cutTest,fluidLiveMean_one M hb,mul_one] at h
  linarith

theorem hit_record_antitone (hb : 0 ≤ b) (hs : b ≤ s) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    let g := cutTest M (r b) (fun _ => 1)
    centeredRecord M n ω s g ≤ centeredRecord M n ω b g := by
  intro g
  unfold centeredRecord
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  unfold g
  rw [fluid_right M hb hs,fluidRecordMean_cutTest,fluidLiveMean_one M hb]
  linarith only [(abs_le.mp (abs_recordAt_sub_le M n ω hb hs (hit_mark M b).2)).2]

/-- This also certifies clearance strictly before the terminal grid
point, including the case where the censoring value would equal a hit. -/
theorem hit_exact_right (hb : 0 ≤ b) (hs : b ≤ s) (n : ℕ)
    (ω : Noise M.toSamplerData n) (hH : completed n s < completed n H)
    (h : -(sqrt (population n) * (s-b)) ≤
      centeredRecord M n ω s (cutTest M (r b) (fun _ => 1))) :
    hit (.gaussian M) H b n ω < completed n H ∧
    sqrt (population n) * (hitTime (.gaussian M) H b n ω - b) =
      -centeredRecord M n ω s (cutTest M (r b) (fun _ => 1)) := by
  let S := RefreshSchedule.gaussian M
  let t := hitTime S H b n ω
  let g := cutTest M (r b) (fun _ => 1)
  have hp : 0 < population n := by unfold population; positivity
  have hr := sqrt_pos.mpr hp
  have hq : S.currentMass n ω (completed n s) < r b := by
    apply (S.one_le_recordAt_strictCut_iff n ω (hb.trans hs) _).mp
    unfold S
    rw [RefreshSchedule.gaussian_recordAt]
    rw [centeredRecord,fluid_right M hb hs] at h
    apply le_of_mul_le_mul_left _ hr
    linarith only [h]
  have hj : hit S H b n ω ≤ completed n s :=
    le_of_not_gt fun hj => hq.not_ge ((lt_hit_iff S H b n ω _).mp hj).2
  have ht : t ≤ s := (div_le_iff₀' hp).mpr ((Nat.cast_le.mpr hj).trans
    (Nat.floor_le (mul_nonneg hp.le (hb.trans hs))))
  have hc : S.currentMass n ω (completed n H) < r b :=
    (S.antitone_currentMass n ω hH.le).trans_lt hq
  have hc' : S.currentMass n ω (completed n t) < r b := by
    rw [show completed n t = hit S H b n ω from completed_grid ..]
    exact (hit_success_iff S H b n ω).mpr hc
  have hi := Shrinking.recordAt_increment_of_cut S ht
    (f := g) (c := 1) (fun _ hx => ite_eq_left hx) hc'
  change S.recordAt n ω s g - S.recordAt n ω (hitTime S H b n ω) g = (s-t)*1 at hi
  unfold g at hi
  rw [recordAt_hit_one S H b n ω hc,mul_one] at hi
  unfold S at hi
  rw [RefreshSchedule.gaussian_recordAt] at hi
  refine ⟨hj.trans_lt hH,?_⟩
  rw [centeredRecord,fluid_right M hb hs]
  change sqrt (population n) * (t-b) = _
  linarith only [congrArg (fun z => sqrt (population n) * z) hi]

theorem hit_inversion_bound (hb : 0 ≤ b) (hs : b ≤ s) (n : ℕ)
    (ω : Noise M.toSamplerData n) (hH : completed n s < completed n H)
    {A E : ℝ} (hw : A + E ≤ sqrt (population n) * (s-b))
    (hz : -A ≤ centeredRecord M n ω b (cutTest M (r b) (fun _ => 1)))
    (he : centeredRecord M n ω b (cutTest M (r b) (fun _ => 1)) -
      centeredRecord M n ω s (cutTest M (r b) (fun _ => 1)) < E) :
    hit (.gaussian M) H b n ω < completed n H ∧
      |sqrt (population n) * (hitTime (.gaussian M) H b n ω - b) +
        centeredRecord M n ω b (cutTest M (r b) (fun _ => 1))| < E := by
  obtain ⟨hk,h⟩ := hit_exact_right M hb hs n ω hH (by linarith only [hw,hz,he])
  refine ⟨hk,?_⟩
  rw [h,neg_add_eq_sub,abs_of_nonneg (sub_nonneg.mpr (hit_record_antitone M hb hs n ω))]
  exact he

end ParticleReview.Moderate
