module

public import LocalPhysicalDriftLimit
public import RecordCutPolygonTightness

/-! # The live trace coefficient and measurability of the full-time comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- The coefficient of the constant-one cut in G5.42, with zero contribution
at the initial time. Only positive times evaluate a physical shell trace. -/
def liveTraceCoeff (M : Model d) (f : Point d → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then tau M (r t) f else 0

theorem abs_liveTraceCoeff_le (M : Model d) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (t : ℝ) : |liveTraceCoeff M f t| ≤ B := by
  unfold liveTraceCoeff
  split_ifs with ht
  · exact trace_bound M ht hb
  · simpa using (abs_nonneg _).trans (hb 0)

theorem continuousAt_liveTraceCoeff (M : Model d) {f : Point d → ℝ}
    (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (liveTraceCoeff M f) t := by
  have ha : r t ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have hτ := continuousAt_tau_wordTest M hf hb [] ha (by simp [wordCutMasses])
  have h : ContinuousAt (fun s => tau M (r s) f) t :=
    hτ.comp (show ContinuousAt r t from (continuous_exp.comp continuous_id.neg).continuousAt)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  simp [liveTraceCoeff,hs]

theorem correctedCut_eq_liveTraceCoeff (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) (i : Fin l) :
    correctedCut M F n ω t i = fluctuation M F n ω t (.cut i) -
      liveTraceCoeff M (F.base i) t * fluctuation M F n ω t (.cut F.oneIndex) := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, correctedCut, liveTraceCoeff]
  · simp [correctedCut,liveTraceCoeff,h,h.ne']

theorem fluctuation_cut_one_zero (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) : fluctuation M F n ω 0 (.cut F.oneIndex) = 0 := by
  simp [fluctuation, observation, centre, F.one_eq, recordAt, recordMean, completed,
    r, cutTest, M.mass_lt_one, liveMean, fluidLiveMean, show (n : ℝ) + 2 ≠ 0 by positivity]

private theorem right_correctedCut (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (i : Fin l) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt (fun s => correctedCut M F n ω s i) (Ici t) t := by
  obtain ⟨B,hB⟩ := F.bounded_base i
  let Y := fluctuation M F n ω
  let c := liveTraceCoeff M (F.base i)
  have hz := continuousWithinAt_recordCutValue M F n ω (.inr i) t ht
  have h1 := continuousWithinAt_recordCutValue M F n ω (.inr F.oneIndex) t ht
  have hc : Tendsto (fun s => c s * Y s (.cut F.oneIndex)) (𝓝[≥] t)
      (𝓝 (c t * Y t (.cut F.oneIndex))) := by
    rcases ht.eq_or_lt with h | h
    · subst t
      have he : Y 0 (.cut F.oneIndex) = 0 := fluctuation_cut_one_zero M F n ω
      rw [he,mul_zero]
      exact bdd_le_mul_tendsto_zero' B (Eventually.of_forall (abs_liveTraceCoeff_le M hB))
        (by simpa only [recordCutCoord,fluctuation_cut_one_zero] using h1.tendsto)
    · exact (continuousAt_liveTraceCoeff M (F.continuous_base i) hB h).continuousWithinAt.tendsto.mul
        h1.tendsto
  rw [ContinuousWithinAt,correctedCut_eq_liveTraceCoeff M F n ω ht]
  apply (hz.tendsto.sub hc).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (correctedCut_eq_liveTraceCoeff M F n ω (ht.trans hs) i).symm

/-- Each row admits a deterministic uniform bound, including the initial and terminal values. -/
theorem live_companion_row_bound (M : Model d) (F : Tests M m l) (n : ℕ) (H : ℝ) (i : Fin l) :
    ∃ C : ℝ, ∀ ω (t : ClockInterval H),
      |fluctuation M F n ω t (.live i) - correctedCut M F n ω t i| ≤ C := by
  obtain ⟨B,hB⟩ := F.bounded_base i
  obtain ⟨Z,hZ⟩ := recordCut_raw_bound M F n H (.inr i)
  obtain ⟨U,hU⟩ := recordCut_raw_bound M F n H (.inr F.oneIndex)
  refine ⟨sqrt (population n) * (B+B) + (Z + B*U), fun ω t => ?_⟩
  have hl : |liveMean M.toSamplerData n ω (completed n t) (F.base i)| ≤ B := by
    rw [liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_iff₀ (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ => hB _)).trans_eq
      (by simp [Label,mul_comm]))
  rw [correctedCut_eq_liveTraceCoeff M F n ω t.2.1]
  apply (abs_sub ..).trans (add_le_add ?_ ((abs_sub ..).trans (add_le_add (hZ ω t) ?_)))
  · change |sqrt (population n) * (_ - fluidLiveMean M t (F.base i))| ≤ _
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add hl (abs_fluidMean_borel_le M t.2.1 hB))) (sqrt_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul (abs_liveTraceCoeff_le M hB _) (hU ω t) (abs_nonneg _)
      ((abs_nonneg _).trans (hB 0))

/-- The row supremum of the physical live comparison is Borel. -/
theorem measurable_sup_live_companion (M : Model d) (F : Tests M m l) (n : ℕ)
    (hH : 0 ≤ H) (i : Fin l) :
    Measurable (supError H (fun ω t => fluctuation M F n ω t (.live i) - correctedCut M F n ω t i)) := by
  apply measurable_supError_of_right hH
  · intro t ht
    simp_rw [correctedCut_eq_liveTraceCoeff M F n _ ht.1]
    exact (((measurable_liveMean _ n (completed n t) (F.continuous_base i).measurable).sub_const
      (fluidLiveMean M t (F.base i))).const_mul _).sub ((measurable_recordCutValue M F n t (.inr i)).sub
        ((measurable_recordCutValue M F n t (.inr F.oneIndex)).const_mul _))
  · intro ω t ht
    have hl : Tendsto (fun s => liveMean M.toSamplerData n ω (completed n s) (F.base i))
        (𝓝[≥] t) (𝓝 (liveMean M.toSamplerData n ω (completed n t) (F.base i))) :=
      tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
        congrArg (fun k => liveMean M.toSamplerData n ω k (F.base i)) hs.symm)
    exact ((hl.sub (continuous_fluidLiveMean_borel M (F.continuous_base i).measurable
      (F.bounded_base i).choose_spec).continuousWithinAt.tendsto).const_mul _).sub
      (right_correctedCut M F n ω i ht.1)
  · intro ω
    obtain ⟨C,hC⟩ := live_companion_row_bound M F n H i
    exact ⟨C,fun t ht => hC ω ⟨t,ht⟩⟩

end NestedSampling
