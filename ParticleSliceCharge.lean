module

public import ParticleSlicePrefix
public import ParticlePoolReports
import ParticleShrinkingInfinite

/-! # Positive labels and eventual strict hits

Until the first positive deletion, each positive birth increases the
number of positive labels by one. Once a positive deletion has occurred
its weighted contribution remains in every later dead sum, while the live
term vanishes for every fixed population. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling Set
namespace ParticleReview.Slice
open Menu Location
variable {X : Type*} {n k : ℕ} {z L : X → ℝ} {B δ : ℝ}

def charge (L : X → ℝ) {n : ℕ} (Y : Label n → X) : ℝ :=
  ∑ i, if 0 < L (Y i) then (1:ℝ) else 0

def paid (z L : X → ℝ) {n : ℕ} (h : History X n) (k : ℕ) : Prop :=
  ∃ j < k, 0 < L ((h j).1 (victimRank z (h j).1 (h j).2.1))

theorem measurableSet_paid [MeasurableSpace X] (hz : Measurable z) (hL : Measurable L)
    (n k : ℕ) : MeasurableSet {h : History X n | paid z L h k} := by
  simp only [paid,ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  have hj : Measurable (fun h : History X n => h j) := measurable_pi_apply j
  have hv := (measurable_victimRank hz n).comp (hj.fst.prodMk hj.snd.fst)
  exact (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (hL.comp (Mix.measurable_select hj.fst hv)))

theorem measurable_charge [MeasurableSpace X] (hL : Measurable L) (n : ℕ) :
    Measurable (charge (n := n) L) :=
  Finset.measurable_fun_sum _ fun i _ => Measurable.ite
    (measurableSet_lt measurable_const (hL.comp (measurable_pi_apply i)))
    measurable_const measurable_const

theorem charge_nonneg (L : X → ℝ) (Y : Label n → X) : 0 ≤ charge L Y :=
  Finset.sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl

theorem charge_le (L : X → ℝ) (Y : Label n → X) : charge L Y ≤ population n := by
  refine le_trans (b := ∑ _ : Label n, (1 : ℝ)) (Finset.sum_le_sum fun _ _ => ?_) ?_
  · split <;> simp
  · simp [Label,population]

theorem charge_update (L : X → ℝ) (Y : Label n → X) (v : Label n) (x : X)
    (hv : ¬ 0 < L (Y v)) :
    charge L (Function.update Y v x) = charge L Y + (if 0 < L x then (1:ℝ) else 0) := by
  let f := fun y => if 0 < L y then (1:ℝ) else 0
  change (∑ j, (f ∘ Function.update Y v x) j) = (∑ j, (f ∘ Y) j) + f x
  rw [Function.comp_update, Finset.sum_update_of_mem (Finset.mem_univ v),
    Finset.sdiff_singleton_eq_erase, ← Finset.sum_erase_add Finset.univ (f ∘ Y) (Finset.mem_univ v)]
  simp only [Function.comp_apply,f,hv,ite_false,zero_add,add_comm]

/-- One positive deletion suffices on any labelled history. No lower
bound on its score or on the later live scores is required. -/
theorem paid_hit {h : History X n} (h0 : ∀ x, 0 ≤ L x) (hb : ∀ x, |L x| ≤ B)
    (hδ : 0 < δ) (hp : paid z L h k) : History.index z L δ n h ≠ 0 := by
  obtain ⟨j,_,hj⟩ := hp
  let d := fun i => eventWeight n (i+1) * L ((h i).1 (victimRank z (h i).1 (h i).2.1))
  have hd : 0 < d j := mul_pos (eventWeight_succ_pos _ _) hj
  have ht : Tendsto (fun m => remainingWeight n m * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using (Shrinking.remainingWeight_tendsto n).mul_const B
  obtain ⟨m,hm,hs⟩ := ((eventually_gt_atTop j).and
    (ht.eventually_lt_const (mul_pos hδ hd))).exists
  have hlive : History.liveMean L n m h ≤ B := by
    rw [History.liveMean,div_le_iff₀ (by positivity),mul_comm]
    simpa [Label] using Finset.sum_le_sum (s := Finset.univ) (f := fun i => L ((h m).1 i))
      (g := fun _ => B) (fun _ _ => (le_abs_self _).trans (hb _))
  have hdead : d j ≤ History.deadSum z L n m h :=
    Finset.single_le_sum (f := d) (fun i _ => mul_nonneg (eventWeight_succ_pos n i).le (h0 _))
      (Finset.mem_range.mpr hm)
  have hg : History.gap z L δ n m h < 0 :=
    sub_neg.mpr (((mul_le_mul_of_nonneg_left hlive (Real.exp_pos _).le).trans_lt hs).trans_le
      (mul_le_mul_of_nonneg_left hdead hδ.le))
  exact fun he => (History.first z L δ n h).1.mp he ⟨m,by omega,hg⟩

end ParticleReview.Slice
