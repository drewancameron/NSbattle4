module

public import ParticleFloorFailure
public import ParticleFloorInputs
import ParticleAdaptiveRank

/-! # Transfer moments to raw survivor tuning

The cutoff and record suprema are at most a deterministic constant times
the square root of the population on every row. Pay this cost only on
the event that a survivor covariance falls below the chosen floor. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ H : ℝ}

private theorem rare_transfer {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {N C D B : ℝ} {p : ℕ}
    (hp : 0 < p) (hN : 1 ≤ N) (hC : 0 ≤ C) (hX : Measurable X)
    (hx : ∀ ω, ‖X ω‖ ≤ C * sqrt N) (hY : MemLp Y p μ) (hy : lpNorm Y p μ ≤ B)
    {A : Set Ω} (he : ∀ ω ∉ A, X ω = Y ω) (ha : μ.real A ≤ D / N^p) :
    MemLp X p μ ∧ lpNorm X p μ ≤ B + (D*C^p) ^ (p:ℝ)⁻¹ := by
  have hN' : 0 < N := by linarith
  have hs := measurableSet_toMeasurable μ A
  let Z := (toMeasurable μ A).indicator (fun _ => C * N)
  have hz : MemLp Z p μ := (memLp_const _).indicator hs.nullMeasurableSet
  have hi : lpNorm Z p μ ≤ (D*C^p) ^ (p:ℝ)⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      hz.aestronglyMeasurable,ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast]
    apply Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _)
      _ (by positivity)
    have heq : (fun ω => ‖Z ω‖ ^ p) = (toMeasurable μ A).indicator (fun _ => (C*N)^p) := by
      funext ω
      by_cases h : ω ∈ toMeasurable μ A <;>
        simp [Z,h,Real.norm_of_nonneg (mul_nonneg hC hN'.le),hp.ne']
    rw [heq,integral_indicator hs,setIntegral_const,smul_eq_mul,
      measureReal_def,measure_toMeasurable,← measureReal_def]
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (C*N)^p)).trans_eq ?_
    rw [mul_pow]
    field_simp
  have hd (ω) : ‖X ω‖ ≤ ((fun ω => ‖Y ω‖) + Z) ω := by
    change ‖X ω‖ ≤ ‖Y ω‖ + Z ω
    by_cases h : ω ∈ toMeasurable μ A
    · have hl : sqrt N ≤ N := (Real.sqrt_le_iff).mpr ⟨hN'.le,by nlinarith⟩
      rw [show Z ω = C*N from indicator_of_mem h _]
      exact (hx ω).trans ((mul_le_mul_of_nonneg_left hl hC).trans
        (le_add_of_nonneg_left (norm_nonneg _)))
    · rw [he ω (fun hA => h (subset_toMeasurable μ A hA)),show Z ω = 0 from indicator_of_notMem h _,
        add_zero]
  refine ⟨(hY.norm.add hz).mono' hX.aestronglyMeasurable (ae_of_all _ hd),
    (lpNorm_mono_real (hY.norm.add hz) hd).trans ?_⟩
  refine (lpNorm_add_le hY.norm (by exact_mod_cast hp : 1 ≤ (p:ENNReal))).trans ?_
  rw [lpNorm_norm hY.aestronglyMeasurable]
  exact add_le_add hy hi

theorem raw_floor_removal (hκ : 0 < κ) (hH : 0 ≤ H) (E : FloorEstimates M κ H) :
    (rawRule M κ).CutoffMoments H ∧ (rawRule M κ).RecordCutMoments H := by
  obtain ⟨m,hm,hfail⟩ := floor_failure_rate M hκ hH E
  let S := floorRule M κ m
  let A := rawRule M κ
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  constructor
  · intro p hp
    obtain ⟨D,hD,hd⟩ := hfail p
    obtain ⟨_,⟨e⟩⟩ := E m hm p hp
    obtain ⟨B,hB,hb⟩ := S.floor_cutoff_moments hm (floorRule_floor M κ m) hH hp e
    refine ⟨B + (D*1^p) ^ (p:ℝ)⁻¹,by positivity,fun n =>
      rare_transfer hp (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
        zero_le_one (A.measurable_scaledCurrentCutoffSup n hH) ?_ (hb n).1 (hb n).2.1 ?_ (hd n)⟩
    · intro ω
      rw [Real.norm_of_nonneg (show 0 ≤ A.scaledCurrentCutoffSup n H ω from
        Real.iSup_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (abs_nonneg _)),one_mul]
      apply ciSup_le
      intro t
      apply mul_le_of_le_one_right (sqrt_nonneg _)
      have ht : r t ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)
      have hl : 0 < r t := exp_pos _
      obtain ⟨h₁,h₂⟩ := A.currentMass_bounds n ω (completed n t)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro ω hω
      have h := floorRule_agreement M hm H ω hω
      refine iSup_congr fun t => ?_
      have ht : completed n (t : ℝ) ≤ completed n H :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity))
      simp only [S,h.currentMass _ ht]
  · intro a F i p hp
    obtain ⟨D,_,hd⟩ := hfail p
    obtain ⟨_,⟨e⟩⟩ := E m hm p hp
    obtain ⟨B,hb⟩ := S.floor_recordCut_moments hm (floorRule_floor M κ m) hH hp e F i
    let C := 2 * (1+H) * (F i).bounded.choose
    have hC : 0 ≤ C := by
      have := (abs_nonneg _).trans ((F i).bounded.choose_spec 0)
      unfold C
      positivity
    refine ⟨B + (D*C^p) ^ (p:ℝ)⁻¹,fun n => ?_⟩
    have hm' : Measurable (supError H (fun ω t => A.recordCutValue F n ω t i)) :=
      measurable_supError_of_right hH (fun t _ => A.measurable_recordCutValue F n t i)
        (fun ω t ht => A.continuousWithinAt_recordCutValue F n ω i t ht.1)
        (fun ω => ⟨_,fun t ht => (A.recordCut_raw_bound F n H i).choose_spec ω ⟨t,ht⟩⟩)
    refine rare_transfer hp (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
      hC hm' ?_ (hb n).1 (hb n).2 ?_ (hd n)
    · intro ω
      change ‖⨆ t : ClockInterval H, |A.recordCutValue F n ω t i|‖ ≤ _
      rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
      apply ciSup_le
      intro t
      refine (A.abs_centeredRecord_le n ω t.2.1 ((F i).test_measurable M t)
        ((F i).test_bound M t)).trans ?_
      rw [show C * sqrt (population n) =
        2 * sqrt (population n) * (1+H) * (F i).bounded.choose by unfold C; ring]
      have := (abs_nonneg _).trans ((F i).bounded.choose_spec 0)
      gcongr
      exact t.2.2
    · intro ω hω
      have h := floorRule_agreement M hm H ω hω
      unfold supError
      refine iSup_congr fun t => ?_
      simp only [S,AdaptiveRule.recordCutValue,AdaptiveRule.centeredRecord,h.recordAt _ t.2]

end ParticleReview
