module

public import ParticleCoordinates
public import ParticleTotalStep
import MovingCutTimeModulus

/-! # A single driving law for threshold reports, records and completed totals

A list can mix coordinate kinds, repeat coordinates and have a singular
covariance. The signed tests implement the four A1 rows before the
backward comparison. The total column uses the response of T1.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem hitError_rowL2_of_comparison (ha : HitComparison S) (hrev : S.Reversible)
    {b : ℝ} (hb : 0 ≤ b) (hH : b < H) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (i : Fin 4) :
    RowL2 M (fun n ω => hitError S H f i n ω b) := by
  obtain ⟨hbd,hm,hl⟩ := ha hrev b H hb hH f hf bf i
  have hle n ω : |hitError S H f i n ω b| ≤ supError b (hitError S H f i n) ω :=
    le_ciSup (hbd n ω) (⟨b,hb,le_rfl⟩ : ClockInterval b)
  exact ⟨fun n => (hm n).mono' (measurable_hitError S H b hf i n).aestronglyMeasurable
    (ae_of_all _ (hle n)), squeeze_zero (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_mono_real (hm n) (hle n)) hl⟩

private theorem hitTest_regular (M : Model d) (b : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C) (i : Fin 4) :
    Measurable (hitTest M b f i) ∧ ∃ D : ℝ, ∀ x, |hitTest M b f i x| ≤ D := by
  obtain ⟨hu,bu⟩ := movingCut_test_bound M (measurable_const (a := (1:ℝ)))
    (fun _ => le_rfl) (r b)
  obtain ⟨hz,bz⟩ := movingCut_test_bound M hf bf (r b)
  have mul {g : Point d → ℝ} (h : Measurable g) {D : ℝ} (hg : ∀ x, |g x| ≤ D) (a : ℝ) :
      Measurable (fun x => a*g x) ∧ ∃ E : ℝ, ∀ x, |a*g x| ≤ E :=
    ⟨h.const_mul _, |a| * D, fun x => (abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _))⟩
  fin_cases i
  · exact mul hu bu (-1)
  · exact mul hu bu (r b)
  · obtain ⟨hm,D,bm⟩ := mul hu bu (fluidLiveMean M b f)
    exact ⟨hz.sub hm, C+D, fun x => (abs_sub ..).trans (add_le_add (bz x) (bm x))⟩
  · exact mul hz bz (r b)

theorem hitError_eq (H : ℝ) {b : ℝ} (hb : 0 ≤ b) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C)
    (i : Fin 4) (n : ℕ) (ω : Noise M.toSamplerData n) :
    hitError S H f i n ω b =
      Real.sqrt (population n) * (hitValue S H b f i n ω - hitCentre M b f i) -
        S.centeredRecord n ω b (hitTest M b f i) := by
  obtain ⟨hu,bu⟩ := movingCut_test_bound M (measurable_const (a := (1:ℝ)))
    (fun _ => le_rfl) (r b)
  obtain ⟨hz,bz⟩ := movingCut_test_bound M hf bf (r b)
  let m := fluidLiveMean M b f
  let u := cutTest M (r b) (fun _ => 1)
  have hmu (x) : |m * u x| ≤ |m| * |1| := (abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (bu x) (abs_nonneg _))
  have hsub := S.centeredRecord_sub_bounded n ω hb hz (hu.const_mul m) bz hmu
  dsimp only [m,u] at hsub
  have hn (g : Point d → ℝ) :
      S.centeredRecord n ω b (fun x => -g x) = -S.centeredRecord n ω b g := by
    simpa using S.centeredRecord_mul n ω b g (-1)
  fin_cases i <;> simp [hitError, hitValue, hitCentre, hitTest, hsub, S.centeredRecord_mul, hn]

inductive Kind
  | record
  | threshold (i : Fin 4)
  | total

/-- Levels are strictly below the cap, while records and totals can be at H. -/
structure Report (d : ℕ) (H : ℝ) where
  kind : Kind
  time : ClockInterval H
  mark : Point d → ℝ
  measurable : Measurable mark
  bounded : ∃ C : ℝ, ∀ x, |mark x| ≤ C
  interior : ∀ i, kind = .threshold i → (time : ℝ) < H

/-- Pointwise centred fluctuations under the original product row law. -/
def reportValue (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match q.kind with
  | .record => S.centeredRecord n ω q.time q.mark
  | .threshold i => Real.sqrt (population n) *
      (hitValue S H q.time q.mark i n ω - hitCentre M q.time q.mark i)
  | .total => Real.sqrt (population n) * (totalAt S q.time q.mark n ω - ∫ x, q.mark x ∂M.prior)

def reportCurve (q : Report d H) (s : ℝ) : Point d → ℝ :=
  match q.kind with
  | .record => refreshBackward M S.moves s q.time q.mark
  | .threshold i => refreshBackward M S.moves s q.time (hitTest M q.time q.mark i)
  | .total => totalCurve S q.time q.mark s

def reportCov (Q : Fin p → Report d H) : Matrix (Fin p) (Fin p) ℝ :=
  generalDrivingCovMatrix M (fun i => (Q i).time)
    (fun i => reportCurve S (Q i) 0) (fun i => reportCurve S (Q i))

theorem measurable_reportValue (q : Report d H) (n : ℕ) :
    Measurable (reportValue S q n) := by
  change Measurable (fun ω => reportValue S q n ω)
  unfold reportValue
  cases q.kind with
  | record => exact S.measurable_recordSourceValue .record q.time q.mark q.measurable q.bounded n
  | threshold i => exact ((measurable_hitValue S _ _ q.measurable i n).sub_const _).const_mul _
  | total => exact ((measurable_totalAt S _ q.measurable n).sub_const _).const_mul _

theorem record_rowL2 (hrev : S.Reversible) (t : ClockInterval H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    RowL2 M (fun n ω => S.recordComparisonError n ω t f) := by
  have hu := S.backward_testCurve_on_horizon t f hf bf
  exact S.recordSource_comparison_L2 .record t f hf bf
    (fun _ => S.recordComparisonError_tendsto_of_borel hrev t.2 hf bf.choose_spec)
    (fun n => S.measurable_generalDrivingNoise t _ _ n
      (hu.1 0 ⟨le_rfl,t.2.1.trans t.2.2⟩) hu.1 hu.2.1)

theorem report_comparison (hrev : S.Reversible) (ha : HitComparison S) (ht : TotalComparison S)
    (q : Report d H) :
    RegularCurve H (reportCurve S q) ∧
    RowL2 M (fun n ω => reportValue S q n ω -
      S.generalDrivingNoise q.time (reportCurve S q 0) (reportCurve S q) n ω) := by
  have hH := q.time.2.1.trans q.time.2.2
  unfold reportCurve reportValue
  cases hk : q.kind with
  | record =>
    exact ⟨S.backward_testCurve_on_horizon q.time _ q.measurable q.bounded,
      record_rowL2 S hrev q.time q.measurable q.bounded⟩
  | total =>
    obtain ⟨hm,hb,hu,hc⟩ := ht hrev H hH _ q.time.2 q.mark q.measurable q.bounded
    exact ⟨⟨hm,hb,hu⟩,hc⟩
  | threshold i =>
    obtain ⟨hf,bf⟩ := hitTest_regular M q.time q.measurable q.bounded.choose_spec i
    refine ⟨S.backward_testCurve_on_horizon q.time _ hf bf, ?_⟩
    have h := hitError_rowL2_of_comparison S ha hrev q.time.2.1 (q.interior i hk)
      q.measurable q.bounded i
    apply (h.add (record_rowL2 S hrev q.time hf bf)).congr
    intro n ω
    rw [hitError_eq S H q.time.2.1 q.measurable q.bounded.choose_spec]
    exact sub_add_sub_cancel _ _ _

/-- Transfer any finite vector from one driving array, retaining all covariance blocks. -/
theorem joint_of_comparisons (hrev : S.Reversible) (hH : 0 ≤ H)
    (Q : Fin p → Report d H)
    (hc : ∀ i, RegularCurve H (reportCurve S (Q i)) ∧
      RowL2 M (fun n ω => reportValue S (Q i) n ω -
        S.generalDrivingNoise (Q i).time (reportCurve S (Q i) 0) (reportCurve S (Q i)) n ω)) :
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) := by
  let t i := (Q i).time
  let U i := reportCurve S (Q i)
  let g i := U i 0
  have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH⟩
  have hg i : Measurable (g i) := (hc i).1.1 _ h0
  have hL i : MemLp (g i) 2 M.prior := .of_bound (hg i).aestronglyMeasurable _
    (ae_of_all _ ((hc i).1.2.1.choose_spec _ h0))
  obtain ⟨_,hd⟩ := S.driftBound hrev hH
  exact ⟨S.generalDrivingCovMatrix_posSemidef_of_drift hd hH t g U hg hL (fun i => (hc i).1),
    vector_clt_of_row_L2
      (x := fun n ω i => S.generalDrivingNoise (t i) (g i) (U i) n ω)
      (y := fun n ω i => reportValue S (Q i) n ω)
      (S.generalDrivingNoise_vector_clt hrev hH t g U hg hL (fun i => (hc i).1))
      (fun n i => S.measurable_generalDrivingNoise (t i) _ _ n (hg i) (hc i).1.1 (hc i).1.2.1)
      (fun n i => measurable_reportValue S (Q i) n) (fun i => (hc i).2)⟩

end ParticleReview
