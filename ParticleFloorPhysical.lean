module

public import ParticleFloorClock
public import ParticleFloorBounds
import all ParticleAdaptiveHitMoments
import all ObservationSupMoments

/-! # Physical path and capped report moments from cutoff and record bounds

At a strict level b use the two fixed marks already cut at r b,
including the unit mark. Their record suprema and the cutoff error
control the observations on the miss event as well as on success. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview
open AdaptiveRule
variable {d a : ℕ} (M : Model d) (κ : ℝ) {H : ℝ} (hH : 0 ≤ H)
  (hcut : (rawRule M κ).CutoffMoments H) (hrec : (rawRule M κ).RecordCutMoments H)

include hH hcut hrec

private theorem raw_physical (F : Fin a → PhysicalTest d) (p : ℕ) (hp : 0 < p) :
    let S := rawRule M κ
    let X := fun n ω => pathSup H (S.physicalValue F n ω)
    let Y := fun n ω => pathSup H (S.physicalPolygon F H n ω)
    ∃ B : ℝ, ∀ n,
      MemLp (X n) p (runLaw M.toSamplerData n) ∧ lpNorm (X n) p (runLaw M.toSamplerData n) ≤ B ∧
      MemLp (Y n) p (runLaw M.toSamplerData n) ∧ lpNorm (Y n) p (runLaw M.toSamplerData n) ≤ B := by
  intro S X Y
  have hcoord (i : Fin a) : ∃ D : ℝ, ∀ n,
      let U := supError H (fun ω t => S.physicalValue F n ω t i)
      MemLp U p (runLaw M.toSamplerData n) ∧ lpNorm U p (runLaw M.toSamplerData n) ≤ D := by
    unfold physicalValue physicalObservation
    cases F i with
    | recordCut f => exact hrec (fun _ : Fin 1 => f) 0 p hp
    | mass h =>
      obtain ⟨B,_,hb⟩ := raw_scaledMass_moments M κ hH hcut h p hp
      exact ⟨B,hb⟩
    | logClock h =>
      obtain ⟨B,_,hb⟩ := raw_scaledLogClock_moments M κ hH hcut h p hp
      exact ⟨B,hb⟩
  choose B hB using hcoord
  refine ⟨∑ i, B i, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let U := fun i => supError H (fun ω t => S.physicalValue F n ω t i)
  have hm (i) : MemLp (U i) p μ := (hB i n).1
  have hs : MemLp (∑ i, U i) p μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hm i)
  have hrep := S.finiteJumpExpansion_physical F hH n
  have hx (ω) : ‖X n ω‖ ≤ (∑ i, U i) ω := by
    have he : X n ω = ‖fun i => U i ω‖ :=
      pathSup_eq_norm_coordinate_sup (S.physicalValue F n ω) (hrep.bounded ω)
    have hu (i) : 0 ≤ U i ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
    rw [he, norm_norm, Finset.sum_apply]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hu i)).mpr fun i => ?_
    rw [Real.norm_of_nonneg (hu i)]
    exact Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i)
  have hy (ω) : ‖Y n ω‖ ≤ (∑ i, U i) ω := by
    have hn : 0 ≤ Y n ω := Real.iSup_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    exact (pathSup_polygon_le (by omega : 0 < n+2) (S.physicalValue F n ω)
      (hrep.bounded ω)).trans ((le_abs_self _).trans (hx ω))
  have hb : lpNorm (∑ i, U i) p μ ≤ ∑ i, B i :=
    (lpNorm_sum_le (fun i _ => hm i) (by exact_mod_cast hp : (1 : ENNReal) ≤ p)).trans
      (Finset.sum_le_sum fun i _ => (hB i n).2)
  exact ⟨hs.mono' (S.measurable_physical_pathSup F hH n).aestronglyMeasurable
      (ae_of_all _ hx), (lpNorm_mono_real hs hx).trans hb,
    hs.mono' (S.measurable_physical_polygon_pathSup F H n).aestronglyMeasurable
      (ae_of_all _ hy), (lpNorm_mono_real hs hy).trans hb⟩

private theorem raw_hits {b : ℝ} {f : Point d → ℝ} (hb : b ∈ Icc 0 H)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (i : Fin 4) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n,
      let X := fun ω => Real.sqrt (population n) *
        (AdaptiveRule.hitValue (rawRule M κ) H b f i n ω - hitCentre M b f i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K := by
  let S := rawRule M κ
  obtain ⟨D,hD⟩ := bf
  have hd := (abs_nonneg _).trans (hD 0)
  have hr : 0 < r H := Real.exp_pos _
  obtain ⟨P,hP,hQ⟩ := hcut p hp
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf hD (r b)
  obtain ⟨hg1,bg1⟩ := movingCut_test_bound M measurable_const (fun _ => abs_one.le) (r b)
  obtain ⟨K,hK⟩ := hrec (fun _ : Fin 1 =>
    ⟨cutTest M (r b) f,hg,⟨D,bg⟩,false⟩) 0 p hp
  obtain ⟨L,hL⟩ := hrec (fun _ : Fin 1 =>
    ⟨cutTest M (r b) (fun _ => 1),hg1,⟨1,bg1⟩,false⟩) 0 p hp
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  refine ⟨K + (1+D)*(L + 3*((r H)⁻¹*P+1) + H),?_⟩
  intro n X
  let μ := runLaw M.toSamplerData n
  let Q := S.scaledCurrentCutoffSup n H
  let A : Noise M.toSamplerData n → ℝ := fun _ => 1
  let V : Noise M.toSamplerData n → ℝ := fun _ => H
  let W := (r H)⁻¹ • Q + A
  let Z := markSup S H b f n
  let U := markSup S H b (fun _ => 1) n
  let Y := Z + (1+D) • (U + (3:ℝ) • W + V)
  have hX : Measurable X := ((AdaptiveRule.measurable_hitValue S H b hf i n).sub_const _).const_mul _
  have hdom (ω) : ‖X ω‖ ≤ Y ω := by
    have he : W ω = timeSup S H n ω := by
      simp only [W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Q,A,timeSup]
      ring
    simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
    exact hit_bound_sup S hb hf hD i n ω
  have hq : MemLp Q p μ := (hQ n).1
  have ha : MemLp A p μ := memLp_const _
  have hv : MemLp V p μ := memLp_const _
  have hw : MemLp W p μ := (hq.const_smul _).add ha
  have hz : MemLp Z p μ := (hK n).1
  have hu : MemLp U p μ := (hL n).1
  have hsum := hu.add (hw.const_smul (3:ℝ))
  have hY : MemLp Y p μ := hz.add ((hsum.add hv).const_smul _)
  refine ⟨hY.mono' hX.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hY hdom).trans ?_⟩
  refine (lpNorm_add_le hz hp').trans (add_le_add (hK n).2 ?_)
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+D)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (lpNorm_add_le hsum hp').trans (add_le_add ?_ ?_)
  · refine (lpNorm_add_le hu hp').trans (add_le_add (hL n).2 ?_)
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (lpNorm_add_le (hq.const_smul _) hp').trans (add_le_add ?_ ?_)
    · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ (r H)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hQ n).2 (by positivity)
    · simp [A,μ,hp.ne']
  · simp [V,μ,hp.ne',Real.norm_of_nonneg hH]

/-- II.5 on the original empirical algorithm, for all fixed test families. -/
theorem raw_floorMoments : (rawRule M κ).FloorMoments H := by
  let S := rawRule M κ
  refine ⟨?_,fun F p hp => raw_physical M κ hH hcut hrec F p hp⟩
  intro q k hk
  cases q with
  | threshold b hb f hf bf i =>
    exact raw_hits M κ hH hcut hrec ⟨hb.1,hb.2.le⟩ hf bf i k hk
  | physical t g =>
    let F := fun _ : Fin 1 => g
    obtain ⟨D,hd⟩ := raw_physical M κ hH hcut hrec F k hk
    refine ⟨D,fun n => ?_⟩
    have hle (ω) : ‖S.physicalValue F n ω t 0‖ ≤ pathSup H (S.physicalValue F n ω) :=
      (norm_le_pi_norm _ 0).trans (le_ciSup (S.finiteJumpExpansion_physical F hH n |>.bounded ω) t)
    exact ⟨(hd n).1.mono' (S.measurable_physicalValue F n t 0).aestronglyMeasurable
      (ae_of_all _ hle),(lpNorm_mono_real (hd n).1 hle).trans (hd n).2.1⟩

end ParticleReview
