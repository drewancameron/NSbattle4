module

public import ParticleG3Cell
public import ParticleG3Trim
public import ParticleG3SeedWeight
public import ParticleG3Slot

/-! # G3. Weighted drift cancellation for the completed total

A single predictable family weight multiplies the centred birth, the
historical decrement, and the centred survivor sum. In the linear terms
of the pair recursion this weight is the other slot before the event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t C B : ℝ} {g : Point d → ℝ}

private theorem totalCell_record (t : ℝ) (g : Point d → ℝ)
    (n j : ℕ) (ω : Noise M.toSamplerData n) (a : Label n) :
    let v := familyGrid n (j+1)
    let b := r (familyGrid n j)
    let q := S.currentMass n ω j
    familyRecord S n j a ω (totalCellError S t g n j q) =
      familyDecrement S n j a ω (totalTail S t g) -
        1/population n * (familyRecord S n j a ω (cutTest M b
          (refreshProduct M S.moves q (totalCurve S t g v))) -
          familyRecord S n j a ω (cutTest M b (fun y => r v * g y))) := by
  intro v b q
  unfold totalCellError familyDecrement
  rw [familyRecord_sub, familyRecord_sub,← familyRecord_sub S n j a ω (cutTest M b _)]
  congr 1
  unfold familyRecord
  rw [mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

private theorem totalCell_linear (t : ℝ) (g : Point d → ℝ)
    (n j : ℕ) (ω : Noise M.toSamplerData n) (W : Label n → ℝ) :
    let v := familyGrid n (j+1)
    let f := totalCurve S t g v
    let p := fun y => r v * g y
    familyCrossError S n j ω W f + familyTrimError S n j ω W f -
      parentTrimError S n j ω W p -
      (∑ a, W a * familyRecord S n j a ω (totalCellError S t g n j (S.currentMass n ω j))) =
      W (family S n ω j (parentLabel S n j ω)) * f (S.birth n ω (j+1)) -
        ∑ a, W a * (familyDecrement S n j a ω (totalTail S t g) +
          r v / (n+1:ℝ) * familySurvivor S n j a ω g) := by
  intro v f p
  have hN : 0 < population n := by unfold population; positivity
  have hp a : familySurvivor S n j a ω p = r v * familySurvivor S n j a ω g := by
    unfold familySurvivor p
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  rw [familyCrossError,familyTrimError,sub_add_sub_cancel,parentTrimError,
    sub_sub,sub_sub,Finset.sum_div,Finset.sum_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hp,totalCell_record]
  dsimp only [f,p,v,familyGrid]
  field_simp
  ring

private theorem totalScore_uncentered (hrev : S.Reversible) (ht : 0 ≤ t)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C)
    (hBC : totalTailBound t C ≤ B) (W : G3Array M)
    (hm : ∀ n j, j < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n j] (W n j a))
    (hb : ∀ n j, j < completed n t → ∀ a ω, |W n j a ω| ≤ B * familyRecordCount S n j a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      (W n j (family S n ω j (parentLabel S n j ω)) ω *
        totalCurve S t g (familyGrid n (j+1)) (S.birth n ω (j+1)) -
        ∑ a, W n j a ω * (familyDecrement S n j a ω (totalTail S t g) +
          r (familyGrid n (j+1)) / (n+1:ℝ) * familySurvivor S n j a ω g))) / population n) := by
  let f n j := totalCurve S t g (familyGrid n (j+1))
  let p n j := fun y => r (familyGrid n (j+1)) * g y
  have hC := (abs_nonneg _).trans (bg 0)
  have hCB := (totalTailBound_ge ht hC).trans hBC
  have hB := hC.trans hCB
  have hf (n j : ℕ) (hj : j < completed n t) : Measurable (f n j) :=
    measurable_totalCurve S hg (familyGrid_mem ht hj).1 (familyGrid_mem ht hj).2
  have bf (n j : ℕ) (hj : j < completed n t) (x) : |f n j x| ≤ B :=
    (totalCurve_abs_bound S bg (familyGrid_mem ht hj) x).trans hBC
  have bp (n j : ℕ) (hj : j < completed n t) (x) : |p n j x| ≤ B :=
    (weightedMark_bound bg (familyGrid_mem ht hj).1 x).trans hCB
  have hc := FamilySmall.of_limit (M := M)
    (X := fun n ω => (∑ j ∈ Finset.range (completed n t),
      familyCrossError S n j ω (fun a => W n j a ω) (f n j)) / population n)
    (fun n => (integrable_finsetSum _ fun j hj => integrable_familyCrossError S n j hB
      (hm n j (Finset.mem_range.mp hj)) (hb n j (Finset.mem_range.mp hj))
      (hf n j (Finset.mem_range.mp hj)) (bf n j (Finset.mem_range.mp hj))).div_const _)
    (familyCross_limit S ht hB W f hm hb hf bf)
  have ha := FamilySmall.of_limit (M := M)
    (familyTrim_integrable S hrev ht hB W f hm hb hf bf)
    (familyTrim_limit S hrev ht hB W f hm hb hf bf)
  have hp := parentTrim_small S hrev ht hB W p hm hb (fun _ _ _ => hg.const_mul _) bp
  apply (((hc.add ha).sub hp).sub (small_weighted_totalCell S hrev ht hg bg hBC W hb)).congr
  intro n ω
  rw [← add_div,← sub_div,← sub_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => totalCell_linear S t g n j ω (fun a => W n j a ω)

/-- The full predictable linear estimate, including centring at each birth. -/
theorem totalDecrement_linear (hrev : S.Reversible) (ht : 0 ≤ t)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C)
    (W : G3Array M) (B : ℝ) (hB : 0 ≤ B)
    (hm : ∀ n j, j < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n j] (W n j a))
    (hb : ∀ n j, j < completed n t → ∀ a ω, |W n j a ω| ≤ B * familyRecordCount S n j a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      (W n j (family S n ω j (parentLabel S n j ω)) ω * g3Birth S (totalCurve S t g) n j ω -
        ∑ a, W n j a ω * totalDecrement S t g n j a ω)) / population n) := by
  let m n j := r (familyGrid n (j+1)) * fluidLiveMean M (familyGrid n (j+1)) g
  let V : G3Array M := fun n j a ω => W n j a ω * m n j
  have hC := (abs_nonneg _).trans (bg 0)
  have hv := seedInnovation_weighted_small S ht (mul_nonneg hB hC) V
    (fun n j hj a => (hm n j hj a).mul_const _) (by
      intro n j hj a ω
      have h₀ := (familyGrid_mem ht hj).1
      have hμ : |m n j| ≤ C := by
        unfold m
        rw [abs_mul,abs_of_pos (show 0 < r _ from Real.exp_pos _)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h₀))).trans (abs_fluidLiveMean M h₀ bg)
      unfold V
      rw [abs_mul]
      exact (mul_le_mul (hb n j hj a ω) hμ (abs_nonneg _)
        (mul_nonneg hB (zero_le_one.trans (familyRecordCount_bounds ..).1))).trans_eq (by ring))
  have hb' n j (hj : j < completed n t) a ω :
      |W n j a ω| ≤ max B (totalTailBound t C) * familyRecordCount S n j a ω :=
    (hb n j hj a ω).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (zero_le_one.trans (familyRecordCount_bounds ..).1))
  apply ((totalScore_uncentered S hrev ht hg bg (le_max_right ..) W hm hb').sub hv).congr
  intro n ω
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hs := familyGrid_mem ht (Finset.mem_range.mp hj)
  rw [g3Birth,g3Centered,fluidLiveMean_totalCurve S hrev hs.1 hs.2 hg bg]
  have he a : W n j a ω * totalDecrement S t g n j a ω =
      W n j a ω * (familyDecrement S n j a ω (totalTail S t g) +
        r (familyGrid n (j+1)) / (n+1:ℝ) * familySurvivor S n j a ω g) -
        V n j a ω * seedShare S n j a ω := by
    unfold totalDecrement V m seedShare
    ring
  simp only [he,Finset.sum_sub_distrib,V,m]
  ring

end ParticleReview
