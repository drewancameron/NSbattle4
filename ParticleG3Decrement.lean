module

public import ParticleG3Response
public import ParticleFamilyScore

/-! # G3. The total's predictable family decrement

The historical part is evaluated before inserting the next birth. The
subtraction at the chosen parent is averaged over all N−1 possible seeds.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t C : ℝ} {g : Point d → ℝ}

def totalDecrement (t : ℝ) (g : Point d → ℝ) (n j : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :=
  familyDecrement S n j a ω (totalTail S t g) +
    r (familyGrid n (j+1)) / (n+1:ℝ) * (familySurvivor S n j a ω g -
      fluidLiveMean M (familyGrid n (j+1)) g * familySurvivorCount S n j a ω)

theorem measurable_survivorSum_deletion (n j : ℕ) (a : Label n) (hg : Measurable g) :
    Measurable[deletionSigma M.toSamplerData n j]
      (fun ω => familySurvivor S n j a ω g) := by
  have hX := S.measurable_live_deletionHistory n j
  have hV := measurable_victimLabel S n j
  have hA := measurable_survivorFamily S n j
  let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n j
  refine Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_of_countable (fun f : Fin (n+1) → Label n =>
      if f i = a then (1:ℝ) else 0)).comp hA).mul (hg.comp ?_)
  have hJ := (measurable_of_countable (fun v : Label n => v.succAbove i)).comp hV
  exact (measurable_from_prod_countable_left (f := fun p : (Label n → Point d) × Label n =>
    p.1 p.2) measurable_pi_apply).comp (hX.prodMk hJ)

theorem measurable_totalDecrement (ht : 0 ≤ t) (hg : Measurable g) :
    ∀ n j, j < completed n t → ∀ a,
      Measurable[deletionSigma M.toSamplerData n j] (totalDecrement S t g n j a) := by
  intro n j hj a
  have hm (k : ℕ) (hk : k ≤ completed n t) := (measurable_familyRecord S n j a
    (measurable_totalTail S hg (familyGrid_mem ht hk).1 (familyGrid_mem ht hk).2)).mono
      (completed_le_deletionSigma M.toSamplerData n j) le_rfl
  have hc := (measurable_of_countable (fun v : Fin (n+1) → Label n =>
    ∑ i, if v i = a then (1:ℝ) else 0)).comp (measurable_survivorFamily S n j)
  exact ((hm j hj.le).sub (hm (j+1) hj)).add
    (((measurable_survivorSum_deletion S n j a hg).sub (hc.const_mul _)).const_mul _)

/-- A common envelope for the full response, the mark, and both time moduli. -/
def totalTailBound (t C : ℝ) := 2*C + (2*C*Real.exp (2*t) + 2*(2*C)*Real.exp (2*t)*t)

theorem totalTailBound_ge (ht : 0 ≤ t) (hC : 0 ≤ C) : C ≤ totalTailBound t C := by
  unfold totalTailBound
  exact (show C ≤ 2*C by linarith).trans (le_add_of_nonneg_right (by positivity))

theorem totalTail_decrement_bound (ht : 0 ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C)
    (n j : ℕ) (hj : j < completed n t) (a : Label n) (ω : Noise M.toSamplerData n) :
    |familyDecrement S n j a ω (totalTail S t g)| ≤
      totalTailBound t C / population n * familyRecordCount S n j a ω := by
  rw [familyDecrement,← familyRecord_sub]
  apply familyRecord_bound
  intro x
  let s := familyGrid n j
  let v := familyGrid n (j+1)
  have hs : s ∈ Icc 0 t := familyGrid_mem ht hj.le
  have hv : v ∈ Icc 0 t := familyGrid_mem ht hj
  have hclock : |r s * g x - r v * g x| ≤ C * |s-v| := by
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul (hb x) (r_lipschitz hs.1 hv.1) (abs_nonneg _) ((abs_nonneg _).trans (hb x))
  rw [totalTail,totalTail,sub_sub_sub_comm]
  refine (abs_sub ..).trans ((add_le_add (abs_totalCurve_sub_le S hg hb hs hv x) hclock).trans_eq ?_)
  rw [← add_mul,abs_sub_comm,show v-s = 1 / population n from familyGrid_step ..,
    abs_of_nonneg (by unfold population; positivity),totalTailBound]
  ring

theorem totalDecrement_bound (ht : 0 ≤ t) (hg : Measurable g) (hb : ∀ x, |g x| ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n j, j < completed n t → ∀ a ω,
      |totalDecrement S t g n j a ω| ≤ B / population n * familyRecordCount S n j a ω := by
  have hC := (abs_nonneg _).trans (hb 0)
  have hB := hC.trans (totalTailBound_ge ht hC)
  refine ⟨totalTailBound t C + 4*C,by positivity,?_⟩
  intro n j hj a ω
  let v := familyGrid n (j+1)
  have hv : 0 ≤ v := (familyGrid_mem ht hj).1
  have hN : 0 < population n := by unfold population; positivity
  have hc : 0 ≤ familySurvivorCount S n j a ω :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  have hd := (familySurvivorCount_le_live S n j a ω).trans (familyLiveCount_le_record S n j a ω)
  rw [totalDecrement,add_div,add_mul]
  refine (abs_add_le ..).trans (add_le_add (totalTail_decrement_bound S ht hg hb n j hj a ω) ?_)
  have hh : |familySurvivor S n j a ω g -
      fluidLiveMean M v g * familySurvivorCount S n j a ω| ≤ 2*C * familyRecordCount S n j a ω := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg hc,two_mul,add_mul]
    exact add_le_add ((familySurvivor_bound S n j a ω hb).trans (mul_le_mul_of_nonneg_left hd hC))
      (mul_le_mul (abs_fluidLiveMean M hv hb) hd hc hC)
  have hr : r v / (n+1:ℝ) ≤ 2 / population n := by
    apply (div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
      (by positivity : (0:ℝ) ≤ n+1)).trans
    rw [div_le_div_iff₀ (by positivity) hN,population]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_mul,abs_of_nonneg (div_nonneg (show 0 ≤ r v from (Real.exp_pos _).le) (by positivity :
    (0:ℝ) ≤ n+1))]
  exact (mul_le_mul hr hh (abs_nonneg _) (by positivity)).trans_eq (by ring)

end ParticleReview
