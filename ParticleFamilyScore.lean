module

public import ParticleFamilyDrift
public import ParticleFamilyTrim

/-! # G1, steps 3 and 4. The birth cross term and its time decrement -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t u B : ℝ} {U V : ℝ → Point d → ℝ}

theorem FamilySmall.sub {X Y : ∀ n, Noise M.toSamplerData n → ℝ}
    (hx : FamilySmall M X) (hy : FamilySmall M Y) :
    FamilySmall M (fun n ω => X n ω - Y n ω) := by
  obtain ⟨W,hW,hl,hb⟩ := hy
  have hn : FamilySmall M (fun n ω => - Y n ω) :=
    ⟨W,hW,hl,fun n ω => (abs_neg _).trans_le (hb n ω)⟩
  exact (hx.add hn).congr fun _ _ => (sub_eq_add_neg ..).symm

/-- Frozen record, tested at the right endpoint, before inserting this birth.
Once the other terminal is reached, both the record and its response freeze. -/
def familyBefore (u : ℝ) (V : ℝ → Point d → ℝ) (n j : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :=
  familyRecord S n (min j (completed n u)) a ω (V (familyGrid n (min (j+1) (completed n u))))

def familyScore (n j : ℕ) (ω : Noise M.toSamplerData n) (U : ℝ → Point d → ℝ)
    (u : ℝ) (V : ℝ → Point d → ℝ) :=
  familyBefore S u V n j (family S n ω j (parentLabel S n j ω)) ω *
    U (familyGrid n (j+1)) (S.birth n ω (j+1)) -
    ∑ a, familyBefore S u V n j a ω * familyDecrement S n j a ω U

private theorem cell_linear (n j : ℕ) (ω : Noise M.toSamplerData n)
    (U : ℝ → Point d → ℝ) (W : Label n → ℝ) :
    (∑ a, W a * familyRecord S n j a ω (familyCellError S n j (S.currentMass n ω j) U)) =
      (∑ a, W a * familyDecrement S n j a ω U) -
      (∑ a, W a * familyRecord S n j a ω (cutTest M (r (j/population n))
        (refreshProduct M S.moves (S.currentMass n ω j) (U (familyGrid n (j+1)))))) / population n := by
  rw [Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let F := cutTest M (r (familyGrid n j))
    (refreshProduct M S.moves (S.currentMass n ω j) (U (familyGrid n (j+1))))
  have he : familyRecord S n j a ω (familyCellError S n j (S.currentMass n ω j) U) =
      familyDecrement S n j a ω U - 1/population n * familyRecord S n j a ω F := by
    unfold familyCellError familyDecrement
    rw [familyRecord_sub, familyRecord_sub]
    congr 1
    unfold familyRecord F
    rw [mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..
  rw [he]
  change W a * (_ - 1 / population n * familyRecord S n j a ω F) =
    _ - W a * familyRecord S n j a ω F / population n
  ring

theorem familyScore_small (hrev : S.Reversible) (h : FamilyCurve S t U B)
    (g : FamilyCurve S u V B) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      familyScore S n j ω U u V) / population n) := by
  let W := familyBefore S u V
  let f n j := U (familyGrid n (j+1))
  have hm (n j : ℕ) (_ : j < completed n t) (a : Label n) :
      Measurable[deletionSigma M.toSamplerData n j] (W n j a) :=
    (measurable_familyRecord S n (min j (completed n u)) a
      (g.meas _ (familyGrid_mem g.time (min_le_right (j+1) (completed n u))))).mono
        (((completedFiltration M.toSamplerData n).mono (min_le_left ..)).trans
          (completed_le_deletionSigma M.toSamplerData n j)) le_rfl
  have hb (n j : ℕ) (_ : j < completed n t) (a : Label n) (ω) :
      |W n j a ω| ≤ B * familyRecordCount S n j a ω :=
    (familyRecord_bound S n _ a ω (g.bound _
      (familyGrid_mem g.time (min_le_right (j+1) (completed n u))))).trans
        (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω (min_le_left ..)) h.pos)
  have hf (n j : ℕ) (hj : j < completed n t) : Measurable (f n j) :=
    h.meas _ (familyGrid_mem h.time hj)
  have bf (n j : ℕ) (hj : j < completed n t) : ∀ x, |f n j x| ≤ B :=
    h.bound _ (familyGrid_mem h.time hj)
  have hc := FamilySmall.of_limit (M := M)
    (X := fun n ω => (∑ j ∈ Finset.range (completed n t),
      familyCrossError S n j ω (fun a => W n j a ω) (f n j)) / population n)
    (fun n => (integrable_finsetSum _ fun j hj => integrable_familyCrossError S n j h.pos
      (hm n j (Finset.mem_range.mp hj)) (hb n j (Finset.mem_range.mp hj))
      (hf n j (Finset.mem_range.mp hj)) (bf n j (Finset.mem_range.mp hj))).div_const _)
    (familyCross_limit S h.time h.pos W f hm hb hf bf)
  have ha := FamilySmall.of_limit (M := M)
    (familyTrim_integrable S hrev h.time h.pos W f hm hb hf bf)
    (familyTrim_limit S hrev h.time h.pos W f hm hb hf bf)
  apply ((hc.add ha).sub (small_weighted_cell S hrev h W hb)).congr
  intro n ω
  rw [← add_div,← sub_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cell_linear S n j ω U (fun a => W n j a ω)]
  dsimp only [familyCrossError,familyTrimError,familyScore,f,W]
  ring

end ParticleReview
