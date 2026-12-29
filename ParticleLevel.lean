module

public import ParticleJointLaw
public import ParticleFamilyLive

/-! # A2. Strict level reports on one physical row

The external level varies while the event cap H stays fixed. The order
of the four coordinates agrees with Report.threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M)

structure LevelTest (d : ℕ) where
  mark : Point d → ℝ
  measurable : Measurable mark
  bounded : ∃ C : ℝ, ∀ x, |mark x| ≤ C
  kind : Fin 4

variable (F : Fin a → LevelTest d) (H : ℝ)

def levelValue (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  Real.sqrt (population n) *
    (hitValue S H t (F i).mark (F i).kind n ω - hitCentre M t (F i).mark (F i).kind)

theorem measurable_levelValue (n : ℕ) (t : ℝ) (i : Fin a) :
    Measurable (fun ω => levelValue S F H n ω t i) :=
  ((measurable_hitValue S H t (F i).measurable (F i).kind n).sub_const _).const_mul _

theorem continuous_levelCentre (M : Model d) (f : LevelTest d) :
    Continuous (fun t => hitCentre M t f.mark f.kind) := by
  have hr : Continuous r := Real.continuous_exp.comp continuous_id.neg
  have hm := continuous_fluidLiveMean_borel M f.measurable f.bounded.choose_spec
  unfold hitCentre
  split_ifs
  · exact continuous_id
  · exact hr
  · exact hm
  · exact hr.mul hm

theorem continuousWithinAt_levelValue (n : ℕ) (ω : Noise M.toSamplerData n)
    (i : Fin a) (t : ℝ) (_ht : 0 ≤ t) :
    ContinuousWithinAt (fun s => levelValue S F H n ω s i) (Ici t) t := by
  refine continuousWithinAt_const.mul (ContinuousWithinAt.sub ?_
    (continuous_levelCentre M (F i)).continuousWithinAt)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_hit_right S H t n ω] with s hs
  simp only [hitValue,hs]

theorem level_raw_bound (n : ℕ) (B : ℝ) (i : Fin a) :
    ∃ C : ℝ, ∀ ω (t : ClockInterval B), |levelValue S F H n ω t i| ≤ C := by
  obtain ⟨C,hC⟩ := (F i).bounded
  have hc := (abs_nonneg _).trans (hC 0)
  have hn : 0 < population n := by unfold population; positivity
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).bddAbove_image
    (continuous_levelCentre M (F i)).abs.continuousOn
  refine ⟨|Real.sqrt (population n)| * ((completed n H / population n + 1 + C) + D), fun ω t => ?_⟩
  rw [levelValue, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_sub ..).trans (add_le_add ?_ (hD (mem_image_of_mem _ t.2)))
  have hp : |(1 - 1 / population n) ^ hit S H t n ω| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := hitProduct_bounds n (hit S H t n ω)
    exact (abs_of_nonneg h₁).trans_le h₂
  have hl := abs_liveMean S hC n ω (hit S H t n ω)
  have ht : |(hit S H t n ω : ℝ) / population n| ≤ completed n H / population n := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hit_le S H t n ω)) hn.le
  have h0 : 0 ≤ (completed n H : ℝ) / population n := by positivity
  unfold hitValue
  dsimp only
  split_ifs
  · exact ht.trans (by linarith)
  · exact hp.trans (by linarith)
  · exact hl.trans (by linarith)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (hl.trans (by linarith))

end ParticleReview
