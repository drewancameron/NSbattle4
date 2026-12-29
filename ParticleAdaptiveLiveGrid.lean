module

public import ParticleAdaptiveInitialMass
public import LiveCompanionRegularity

/-! # The adaptive live comparison at zero and on the closed horizon (G5.36–37)

The coefficient can oscillate near zero. Its product with the strict unit cut
is right continuous there because the initial unit cut vanishes identically.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- Error in the live projection, using the interpolated historical record
and the actual live labels after the last completed replacement. -/
def liveResidual (n : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  sqrt (population n) * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f) -
    (S.centeredRecord n ω t (cutTest M (r t) f) - liveTraceCoeff M f t * S.unitCutValue n ω t)

theorem liveResidual_zero (n : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    S.liveResidual n f ω 0 = 0 := by
  rw [liveResidual, centeredRecord, fluidRecordMean_cutTest]
  simp [liveTraceCoeff, recordAt, recordMean, completed, r, cutTest, M.mass_lt_one, liveMean]

theorem liveResidual_row_bound (n : ℕ) (H : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ C : ℝ, ∀ ω (t : ClockInterval H), |S.liveResidual n f ω t| ≤ C := by
  let Z := 2 * sqrt (population n) * (1+H)
  refine ⟨sqrt (population n) * (B+B) + (Z * B + B*(Z * 1)), fun ω t => ?_⟩
  have hl : |S.liveMean n ω (completed n t) f| ≤ B := by
    rw [liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_iff₀ (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ => hb _)).trans_eq
      (by simp [Label,mul_comm]))
  unfold liveResidual
  apply (abs_sub ..).trans (add_le_add ?_ ((abs_sub ..).trans
    (add_le_add (S.movingCutRecord_bound n hf hb ω t (r t)) ?_)))
  · rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add hl (abs_fluidMean_borel_le M t.2.1 hb))) (sqrt_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul (abs_liveTraceCoeff_le M hb _) (S.movingCutRecord_bound n
      (f := fun _ => 1) measurable_const (fun _ => abs_one.le) ω t (r t))
      (abs_nonneg _) ((abs_nonneg _).trans (hb 0))

theorem liveResidual_sup (n : ℕ) {H : ℝ} (hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Continuous f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (supError H (S.liveResidual n f)) ∧
      ∀ ω, ∀ t ∈ Icc 0 H, |S.liveResidual n f ω t| ≤ supError H (S.liveResidual n f) ω := by
  obtain ⟨C,hC⟩ := S.liveResidual_row_bound n H hf.measurable hb
  let A := fun _ : Fin 1 => (⟨f,hf.measurable,⟨B,hb⟩,true⟩ : RecordCutTest d)
  refine ⟨measurable_supError_of_right hH ?_ ?_ (fun ω =>
    ⟨C,fun t ht => hC ω ⟨t,ht⟩⟩),fun ω t ht => le_ciSup
      (f := fun s : ClockInterval H => |S.liveResidual n f ω s|)
      ⟨_,forall_mem_range.mpr (hC ω)⟩ ⟨t,ht⟩⟩
  · intro t _
    have hl : Measurable (fun ω => S.liveMean n ω (completed n t) f) :=
      (Finset.measurable_fun_sum _ fun i _ =>
        hf.measurable.comp ((measurable_pi_apply i).comp (S.measurable_live n _))).div_const _
    exact ((hl.sub_const (fluidLiveMean M t f)).const_mul _).sub
      ((S.measurable_recordCutValue A n t 0).sub ((S.measurable_unitCutValue n t).const_mul _))
  · intro ω t ht
    have hl : Tendsto (fun s => S.liveMean n ω (completed n s) f)
        (𝓝[≥] t) (𝓝 (S.liveMean n ω (completed n t) f)) :=
      tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun s hs =>
        congrArg (fun k => S.liveMean n ω k f) hs.symm)
    have hu : ContinuousWithinAt (S.unitCutValue n ω) (Ici t) t :=
      S.continuousWithinAt_recordCutValue (fun _ : Fin 1 => .unitCut d) n ω 0 t ht.1
    have hc : Tendsto (fun s => liveTraceCoeff M f s * S.unitCutValue n ω s) (𝓝[≥] t)
        (𝓝 (liveTraceCoeff M f t * S.unitCutValue n ω t)) := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        rw [S.unitCutValue_zero,mul_zero]
        exact bdd_le_mul_tendsto_zero' B (Eventually.of_forall (abs_liveTraceCoeff_le M hb))
          (by simpa only [unitCutValue_zero] using hu.tendsto)
      · exact (continuousAt_liveTraceCoeff M hf hb h).continuousWithinAt.tendsto.mul hu.tendsto
    exact ((hl.sub (continuous_fluidLiveMean_borel M hf.measurable hb).continuousWithinAt.tendsto).const_mul
      (sqrt (population n))).sub ((S.continuousWithinAt_recordCutValue A n ω 0 t ht.1).tendsto.sub hc)

end ParticleReview.AdaptiveRule
