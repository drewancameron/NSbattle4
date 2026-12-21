module

public import ParticleG4Drift
public import ParticleG4Trim
public import ParticleFamilyScore

/-! # G4. The birth cross term and its time decrement -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t B : ℝ} {U V : ℝ → Point d → ℝ}

/-- Use only for b ≤ j. Before reset this value depends on the future cloud. -/
def resetBefore (n b j : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (V : ℝ → Point d → ℝ) :=
  resetRecord S n b j a ω (V (familyGrid n (j+1)))

def resetScore (n b j : ℕ) (ω : Noise M.toSamplerData n) (U V : ℝ → Point d → ℝ) :=
  resetBefore S n b j (resetFamily S n ω b j (parentLabel S n j ω)) ω V *
    U (familyGrid n (j+1)) (S.birth n ω (j+1)) -
    ∑ a, resetBefore S n b j a ω V * resetDecrement S n b j a ω U

private theorem cell_linear (n b j : ℕ) (ω : Noise M.toSamplerData n)
    (U : ℝ → Point d → ℝ) (W : Label n → ℝ) :
    (∑ a, W a * resetRecord S n b j a ω (familyCellError S n j (S.currentMass n ω j) U)) =
      (∑ a, W a * resetDecrement S n b j a ω U) -
      (∑ a, W a * resetRecord S n b j a ω (cutTest M (r (j/population n))
        (refreshProduct M S.moves (S.currentMass n ω j) (U (familyGrid n (j+1)))))) / population n := by
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let F := cutTest M (r (familyGrid n j))
    (refreshProduct M S.moves (S.currentMass n ω j) (U (familyGrid n (j+1))))
  have he : resetRecord S n b j a ω (familyCellError S n j (S.currentMass n ω j) U) =
      resetDecrement S n b j a ω U - 1/population n * resetRecord S n b j a ω F := by
    unfold familyCellError resetDecrement
    rw [resetRecord_sub, resetRecord_sub]
    congr 1
    unfold resetRecord F
    rw [mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  rw [he]
  change W a * (_ - 1 / population n * resetRecord S n b j a ω F) =
    _ - W a * resetRecord S n b j a ω F / population n
  ring


theorem resetScore_small (hrev : S.Reversible) (b : ℕ → ℕ) (h : FamilyCurve S t U B)
    (g : FamilyCurve S t V B) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.Ico (b n) (completed n t),
      resetScore S n (b n) j ω U V) / population n) := by
  let W := fun n j (a : Label n) ω =>
    if b n ≤ j then resetBefore S n (b n) j a ω V else 0
  let f n j := U (familyGrid n (j+1))
  have wz (n j : ℕ) (hj : j < b n) (a : Label n) (ω) : W n j a ω = 0 := by
    simp [W,hj.not_ge]
  have hm (n j : ℕ) (hj : j < completed n t) (a : Label n) :
      Measurable[deletionSigma M.toSamplerData n j] (W n j a) := by
    by_cases hbj : b n ≤ j
    · simp only [W,ite_eq_left hbj]
      exact measurable_resetRecord S n (b n) j hbj a (g.meas _ (familyGrid_mem g.time hj))
    · simp only [W,ite_eq_right hbj]
      exact measurable_const
  have hb (n j : ℕ) (hj : j < completed n t) (a : Label n) (ω) :
      |W n j a ω| ≤ B * resetRecordCount S n (b n) j a ω := by
    by_cases hbj : b n ≤ j
    · simp only [W,ite_eq_left hbj]
      exact resetRecord_bound S n (b n) j a ω (g.bound _ (familyGrid_mem g.time hj))
    · rw [wz n j (lt_of_not_ge hbj), abs_zero]
      exact mul_nonneg h.pos (zero_le_one.trans (resetRecordCount_bounds ..).1)
  have hf (n j : ℕ) (hj : j < completed n t) : Measurable (f n j) :=
    h.meas _ (familyGrid_mem h.time hj)
  have bf (n j : ℕ) (hj : j < completed n t) : ∀ x, |f n j x| ≤ B :=
    h.bound _ (familyGrid_mem h.time hj)
  have hc := FamilySmall.of_limit (M := M)
    (X := fun n ω => (∑ j ∈ Finset.range (completed n t),
      resetCrossError S n (b n) j ω (fun a => W n j a ω) (f n j)) / population n)
    (fun n => (integrable_finsetSum _ fun j hj => integrable_resetCrossError S n (b n) j h.pos
      (hm n j (Finset.mem_range.mp hj)) (hb n j (Finset.mem_range.mp hj))
      (hf n j (Finset.mem_range.mp hj)) (bf n j (Finset.mem_range.mp hj))).div_const _)
    (resetCross_limit S h.time h.pos b W f hm hb hf bf)
  have ha := FamilySmall.of_limit (M := M)
    (resetTrim_integrable S hrev h.time h.pos b W f hm hb hf bf wz)
    (resetTrim_limit S hrev h.time h.pos b W f hm hb hf bf wz)
  apply ((hc.add ha).sub (small_reset_weighted_cell S hrev h b W hb)).congr
  intro n ω
  rw [← add_div,← sub_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]

  have he : Finset.Ico (b n) (completed n t) =
      (Finset.range (completed n t)).filter (fun j => b n ≤ j) := by
    ext j
    simp [and_comm]
  rw [he, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell_linear S n (b n) j ω U (fun a => W n j a ω)]
  by_cases hbj : b n ≤ j
  · simp only [resetCrossError,resetTrimError,resetScore,f,W,ite_eq_left hbj]
    ring
  · simp [resetCrossError,resetTrimError,W,hbj]

end ParticleReview
