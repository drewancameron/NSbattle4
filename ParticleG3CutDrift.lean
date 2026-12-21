module

public import ParticleG3SeedWeight
public import ParticleG3Slot
import all ParticleFamilyScore

/-! # G3. Predictable drift of the auxiliary cut score

The constrained mean of the backwards cut response is constant. Its
contribution to the drift is the survivor share of the family, multiplied
by that mean. The realized term uses the actual seed in the same family.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t B C m : ℝ} {U : ℝ → Point d → ℝ}

def cutDecrement (U : ℝ → Point d → ℝ) (m : ℝ) : G3Array M :=
  fun n j a ω => familyDecrement S n j a ω U - m * seedShare S n j a ω

theorem measurable_cutDecrement (h : FamilyCurve S t U C) (m : ℝ) (n j : ℕ)
    (hj : j < completed n t) (a : Label n) :
    Measurable[deletionSigma M.toSamplerData n j] (cutDecrement S U m n j a) := by
  have hF (k : ℕ) (hk : k ≤ completed n t) :=
    (measurable_familyRecord S n j a (h.meas _ (familyGrid_mem h.time hk))).mono
      (completed_le_deletionSigma M.toSamplerData n j) le_rfl
  exact ((hF _ hj.le).sub (hF _ hj)).sub ((measurable_seedShare S n j a).const_mul m)

theorem cutDecrement_bound (h : FamilyCurve S t U C) (m : ℝ) (n j : ℕ)
    (hj : j < completed n t) (a : Label n) (ω : Noise M.toSamplerData n) :
    |cutDecrement S U m n j a ω| ≤
      (C+2*|m|)/population n * familyRecordCount S n j a ω := by
  have hd := zero_le_one.trans (familyRecordCount_bounds S n j a ω).1
  have hN : 0 < population n := by unfold population; positivity
  have hp : 1/(n+1:ℝ) ≤ 2/population n := by
    rw [div_le_div_iff₀ (by positivity) hN]
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := seedShare_le S n j a ω
  rw [← mul_one_div,mul_comm] at hs
  unfold cutDecrement
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg (seedShare_nonneg S n j a ω)]
  exact (add_le_add (familyDecrement_bound S h n j hj a ω)
    (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hp hd)) (abs_nonneg _))).trans_eq
      (by ring)

/-- The uncentred birth and time decrement cancel in a product against
any predictable family weight of at most linear growth in family size. -/
theorem familyDecrement_weighted_small (hrev : S.Reversible) (h : FamilyCurve S t U B)
    (W : G3Array M)
    (hm : ∀ n j, j < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n j] (W n j a))
    (hb : ∀ n j, j < completed n t → ∀ a ω, |W n j a ω| ≤ B * familyRecordCount S n j a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      (W n j (family S n ω j (parentLabel S n j ω)) ω *
        U (familyGrid n (j+1)) (S.birth n ω (j+1)) -
        ∑ a, W n j a ω * familyDecrement S n j a ω U)) / population n) := by
  let f n j := U (familyGrid n (j+1))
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
  dsimp only [familyCrossError,familyTrimError,f]
  ring

theorem cutDecrement_weighted_small (hrev : S.Reversible) (h : FamilyCurve S t U B)
    (hμ : ∀ s ∈ Icc 0 t, fluidLiveMean M s (U s) = m) (W : G3Array M)
    (hm : ∀ n j, j < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n j] (W n j a))
    (hb : ∀ n j, j < completed n t → ∀ a ω, |W n j a ω| ≤ B * familyRecordCount S n j a ω) :
    FamilySmall M (fun n ω => (∑ j ∈ Finset.range (completed n t),
      (W n j (family S n ω j (parentLabel S n j ω)) ω * g3Birth S U n j ω -
        ∑ a, W n j a ω * cutDecrement S U m n j a ω)) / population n) := by
  let V : G3Array M := fun n j a ω => W n j a ω * m
  have hv := seedInnovation_weighted_small S h.time (mul_nonneg h.pos (abs_nonneg m)) V
    (fun n j hj a => (hm n j hj a).mul_const _) (by
      intro n j hj a ω
      rw [show V n j a ω = W n j a ω * m from rfl,abs_mul]
      exact (mul_le_mul_of_nonneg_right (hb n j hj a ω) (abs_nonneg m)).trans_eq (by ring))
  apply ((familyDecrement_weighted_small S hrev h W hm hb).sub hv).congr
  intro n ω
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [g3Birth,g3Centered,hμ _ (familyGrid_mem h.time (Finset.mem_range.mp hj))]
  have he a : W n j a ω * cutDecrement S U m n j a ω =
      W n j a ω * familyDecrement S n j a ω U - V n j a ω * seedShare S n j a ω := by
    unfold cutDecrement V
    ring
  simp only [he,Finset.sum_sub_distrib,V]
  ring

/-- Up to its terminal grid index the auxiliary process equals the
historical cut response centred with the deterministic population mean. -/
theorem g3Path_cut_eq (ht : 0 ≤ t) (hμ : ∀ s ∈ Icc 0 t, fluidLiveMean M s (U s) = m)
    (n k : ℕ) (hk : k ≤ completed n t) (a : Label n) (ω : Noise M.toSamplerData n) :
    g3Path S U (cutDecrement S U m) n k a ω =
      familyRecord S n k a ω (U (familyGrid n k)) - m * seedControl S n k a ω := by
  induction k with
  | zero =>
    simp [g3Path,g3Centered,hμ 0 ⟨le_rfl,ht⟩,familyGrid,familyRecord_zero,seedControl_zero]
  | succ k ih =>
    rw [g3Path_succ,ih (k.le_succ.trans hk),familyRecord_succ,seedControl_succ,
      g3Birth,g3Centered,hμ _ (familyGrid_mem ht hk)]
    unfold cutDecrement familyDecrement seedInnovation
    ring

end ParticleReview
