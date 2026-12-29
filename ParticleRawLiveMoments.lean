module

public import ParticleRawLiveBound
public import ParticleRawMoments
import MovingCutMeasurability
import BorelBirthBracket

/-! # Closed-horizon moments of live means for both raw adaptive algorithms

The two required deterministic cuts are coordinates of the existing physical
path theorem. Their supremum bounds suffice for every bounded Borel mark.
The terminal value is sampled separately in the measurability argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {κ H : ℝ}

namespace AdaptiveRule
variable (S : AdaptiveRule M)

/-- Extract one record or moving cut from a singleton physical list. -/
theorem FloorMoments.recordCut {S : AdaptiveRule M} (h : S.FloorMoments H) :
    S.RecordCutMoments H := by
  intro a F i p hp
  let G := fun _ : Fin 1 => PhysicalTest.recordCut (F i)
  obtain ⟨D,hd⟩ := h.physical G p hp
  refine ⟨D,fun n => ?_⟩
  have he : supError H (fun ω t => S.recordCutValue F n ω t i) =
      fun ω => pathSup H (S.physicalValue G n ω) := by
    funext ω
    unfold supError pathSup
    refine congrArg iSup (funext fun t => ?_)
    change |S.recordCutValue F n ω t i| = ‖fun _ : Fin 1 => S.recordCutValue F n ω t i‖
    rw [pi_norm_const,Real.norm_eq_abs]
  rw [he]
  exact ⟨(hd n).1,(hd n).2.1⟩

theorem measurable_recordCut_supError (F : Fin a → RecordCutTest d) (hH : 0 ≤ H)
    (n : ℕ) (i : Fin a) :
    Measurable (supError H (fun ω t => S.recordCutValue F n ω t i)) :=
  measurable_supError_of_right hH (fun t _ => S.measurable_recordCutValue F n t i)
    (fun ω t ht => S.continuousWithinAt_recordCutValue F n ω i t ht.1)
    (fun ω => ⟨_,fun t ht => (S.recordCut_raw_bound F n H i).choose_spec ω ⟨t,ht⟩⟩)

theorem abs_recordCutValue_le_supError (F : Fin a → RecordCutTest d) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (i : Fin a) :
    |S.recordCutValue F n ω t i| ≤ supError H (fun ω s => S.recordCutValue F n ω s i) ω :=
  le_ciSup (f := fun s : ClockInterval H => |S.recordCutValue F n ω s i|)
    ⟨_,forall_mem_range.mpr ((S.recordCut_raw_bound F n H i).choose_spec ω)⟩ t

theorem measurable_liveMean (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => S.liveMean n ω k f) :=
  (Finset.measurable_fun_sum _ (fun i _ =>
    hf.comp ((measurable_pi_apply i).comp (S.measurable_live n k)))).div_const _

theorem continuousWithinAt_scaled_liveMean (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ContinuousWithinAt (fun s => sqrt (population n) *
      (S.liveMean n ω (completed n s) f - fluidLiveMean M s f)) (Ici t) t := by
  have hl : Tendsto (fun s => S.liveMean n ω (completed n s) f)
      (𝓝[≥] t) (𝓝 (S.liveMean n ω (completed n t) f)) :=
    tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun _ hs =>
      congrArg (fun k => S.liveMean n ω k f) hs.symm)
  exact (hl.sub (continuous_fluidLiveMean_borel M hf hb).continuousWithinAt.tendsto).const_mul _

/-- A deterministic bound by the two moving-cut suprema, valid even at H. -/
theorem live_le_cut_suprema (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |sqrt (population n) * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f)| ≤
      supError H (fun ω s => S.centeredRecord n ω s (cutTest M (r s) f)) ω +
      B * supError H (S.unitCutValue n) ω + 2*B := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hsqrt : 1 ≤ sqrt (population n) := by
    rw [Real.one_le_sqrt,population]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (S.live_le_moving_cuts n ω t.2.1 hb).trans (add_le_add (add_le_add
    (S.abs_recordCutValue_le_supError (fun _ : Fin 1 => ⟨f,hf,⟨B,hb⟩,true⟩) n ω t 0)
    (mul_le_mul_of_nonneg_left
      (S.abs_recordCutValue_le_supError (fun _ : Fin 1 => .unitCut d) n ω t 0) hB))
    (div_le_self (by positivity) hsqrt))

theorem measurable_live_supError (hH : 0 ≤ H) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (supError H (fun ω t => sqrt (population n) *
      (S.liveMean n ω (completed n t) f - fluidLiveMean M t f))) :=
  measurable_supError_of_right hH
    (fun t _ => ((S.measurable_liveMean n (completed n t) hf).sub_const _).const_mul _)
    (fun ω t _ => S.continuousWithinAt_scaled_liveMean n ω t hf hb)
    (fun ω => ⟨_,fun t ht => S.live_le_cut_suprema n ω ⟨t,ht⟩ hf hb⟩)

/-- Positive integer supremum moments for a fixed bounded Borel mark.
The hypotheses apply to the actual row, with no agreement event. -/
theorem live_sup_moment_order_borel (hH : 0 ≤ H) (hrec : S.RecordCutMoments H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (p : ℕ) (hp : 0 < p) :
    ∃ D : ℝ, ∀ n,
      let X := supError H (fun ω t => sqrt (population n) *
        (S.liveMean n ω (completed n t) f - fluidLiveMean M t f))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ D := by
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨C,hC⟩ := hrec (fun _ : Fin 1 => ⟨f,hf,⟨B,hb⟩,true⟩) 0 p hp
  obtain ⟨K,hK⟩ := hrec (fun _ : Fin 1 => .unitCut d) 0 p hp
  refine ⟨C + B*K + 2*B,?_⟩
  intro n X
  let μ := runLaw M.toSamplerData n
  let Z := supError H (fun ω t => S.centeredRecord n ω t (cutTest M (r t) f))
  let U := supError H (S.unitCutValue n)
  let W := Z + B • U + fun _ => 2*B
  have hz : MemLp Z p μ := (hC n).1
  have hu : MemLp U p μ := (hK n).1
  have hw : MemLp W p μ := (hz.add (hu.const_smul B)).add (memLp_const _)
  have hd (ω) : ‖X ω‖ ≤ W ω := by
    have hx : 0 ≤ X ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [Real.norm_of_nonneg hx]
    let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
    exact ciSup_le (fun t => S.live_le_cut_suprema n ω t hf hb)
  refine ⟨hw.mono' (S.measurable_live_supError hH n hf hb).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real hw hd).trans ?_⟩
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  refine (lpNorm_add_le (hz.add (hu.const_smul B)) hp').trans (add_le_add ?_ ?_)
  · refine (lpNorm_add_le hz hp').trans (add_le_add (hC n).2 ?_)
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (hK n).2 hB
  · simp [μ,hp.ne',Real.norm_of_nonneg (by positivity : 0 ≤ 2*B)]

end AdaptiveRule

variable (M : Model d)

theorem raw_recordCut_moments_both (hκ : 0 < κ) (hH : 0 ≤ H) {S : AdaptiveRule M}
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ) : S.RecordCutMoments H :=
  (raw_moments_both M hκ hH hS).recordCut

/-- Closed-horizon live moments on the empirical and oracle rows. -/
theorem raw_live_moments_both (hκ : 0 < κ) (hH : 0 ≤ H) {S : AdaptiveRule M}
    (hS : S = rawRule M κ ∨ S = rawOracleRule M κ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (p : ℕ) (hp : 0 < p) :
    ∃ D : ℝ, ∀ n,
      let X := supError H (fun ω t => sqrt (population n) *
        (S.liveMean n ω (completed n t) f - fluidLiveMean M t f))
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ D :=
  S.live_sup_moment_order_borel hH (raw_recordCut_moments_both M hκ hH hS) hf hb p hp

end ParticleReview
