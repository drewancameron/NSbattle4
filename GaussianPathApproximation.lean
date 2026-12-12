module

public import Challenge
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Finite evaluation approximations on the compact challenge clock -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace NestedSampling
variable {H : ℝ} {ι : Type*} [Fintype ι]

private structure ClockPartition (H ε : ℝ) where
  times : Finset (ClockInterval H)
  weights : PartitionOfUnity times (ClockInterval H) univ
  small : weights.IsSubordinate (fun i => Metric.ball i.val ε)

private theorem clockPartition_nonempty {ε : ℝ} (h : 0 < ε) :
    Nonempty (ClockPartition H ε) := by
  classical
  let U := fun x : ClockInterval H => Metric.ball x ε
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self h⟩)
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : S => U i.val) (fun _ => Metric.isOpen_ball) (by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hx)
      obtain ⟨hi,hx⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)
  exact ⟨⟨S,ρ,hρ⟩⟩

private def ClockPartition.basis {ε : ℝ} (P : ClockPartition H ε) (i : P.times) (j : ι) :
    LimitPaths H ι := by
  classical
  exact ContinuousMap.pi (fun k => if k = j then P.weights i else 0)

private def ClockPartition.approx {ε : ℝ} (P : ClockPartition H ε) (w : LimitPaths H ι) :
    LimitPaths H ι := ∑ i : P.times, ∑ j, w i.val j • P.basis i j

private theorem ClockPartition.approx_apply {ε : ℝ} (P : ClockPartition H ε)
    (w : LimitPaths H ι) (t : ClockInterval H) (k : ι) :
    P.approx w t k = ∑ i, P.weights i t * w i.val k := by
  classical
  simp only [ClockPartition.approx,ContinuousMap.sum_apply,Finset.sum_apply,
    ContinuousMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single k]
  · simp [ClockPartition.basis,mul_comm]
  · intro j _ hj
    simp [ClockPartition.basis,Ne.symm hj]
  · simp

private theorem ClockPartition.sum_weights {ε : ℝ} (P : ClockPartition H ε) (t : ClockInterval H) :
    ∑ i, P.weights i t = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using P.weights.sum_eq_one (mem_univ t)

private theorem ClockPartition.norm_approx {ε : ℝ} (P : ClockPartition H ε) (w : LimitPaths H ι) :
    ‖P.approx w‖ ≤ ‖w‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro k
  rw [P.approx_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, P.weights i t * ‖w‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul,Real.norm_of_nonneg (P.weights.nonneg _ _)]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ k).trans (w.norm_coe_le_norm i.val)) (P.weights.nonneg _ _)
    _ = ‖w‖ := by rw [← Finset.sum_mul,P.sum_weights,one_mul]

private def clockFit (H : ℝ) (n : ℕ) := (clockPartition_nonempty (H := H)
  (ε := 1/((n:ℝ)+1)) (by positivity)).some

private theorem clockFit_tendsto (w : LimitPaths H ι) :
    Tendsto (fun n => (clockFit H n).approx w) atTop (𝓝 w) := by
  classical
  apply Metric.tendsto_atTop.mpr
  intro η hη
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.continuous) (η/2) (half_pos hη)
  have hm : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.eventually_lt_const hδ)
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (half_lt_self hη)⟩
  let P := clockFit H n
  apply (ContinuousMap.dist_le (half_pos hη).le).mpr
  intro t
  apply (dist_pi_le_iff (half_pos hη).le).mpr
  intro k
  rw [P.approx_apply,dist_eq_norm,show (∑ i, P.weights i t * w i.val k) - w t k =
      ∑ i, P.weights i t * (w i.val k - w t k) by
        simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_weights,one_mul]]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, P.weights i t * (η/2) := Finset.sum_le_sum fun i _ => by
      by_cases hz : P.weights i t = 0
      · simp [hz]
      rw [norm_mul,Real.norm_of_nonneg (P.weights.nonneg _ _)]
      apply mul_le_mul_of_nonneg_left _ (P.weights.nonneg _ _)
      have hb := P.small i (subset_closure (show t ∈ Function.support (P.weights i) from hz))
      exact (dist_le_pi_dist (w i.val) (w t) k).trans
        (hu ((dist_comm i.val t ▸ Metric.mem_ball.mp hb).trans (hN n hn))).le
    _ = η/2 := by rw [← Finset.sum_mul,P.sum_weights,one_mul]

/-- Every scalar continuous linear observation of the path is a pointwise limit
of deterministic finite weighted evaluations, dominated by its operator norm. -/
theorem exists_finite_path_evaluations (L : LimitPaths H ι →L[ℝ] ℝ) :
    ∃ (k : ℕ → ℕ) (t : (n : ℕ) → Fin (k n) → ClockInterval H)
      (c : (n : ℕ) → Fin (k n) → ι) (b : (n : ℕ) → Fin (k n) → ℝ),
      (∀ (w : LimitPaths H ι), Tendsto (fun n => ∑ i, b n i * w (t n i) (c n i)) atTop (𝓝 (L w))) ∧
      ∀ n (w : LimitPaths H ι), ‖∑ i, b n i * w (t n i) (c n i)‖ ≤ ‖L‖ * ‖w‖ := by
  classical
  let P := clockFit H
  let e (n : ℕ) := (Fintype.equivFin ((P n).times × ι)).symm
  refine ⟨_,fun n i => (e n i).1.val,fun n i => (e n i).2,
    fun n i => L ((P n).basis (e n i).1 (e n i).2),?_,?_⟩
  all_goals
    have he (n : ℕ) (w : LimitPaths H ι) :
        ∑ i, L ((P n).basis (e n i).1 (e n i).2) * w (e n i).1.val (e n i).2 =
        L ((P n).approx w) := by
      rw [Equiv.sum_comp (e n) (fun i => L ((P n).basis i.1 i.2) * w i.1.val i.2),
        Fintype.sum_prod_type]
      simp [ClockPartition.approx,map_sum,mul_comm]
  · intro w
    simp_rw [he]
    exact L.continuous.continuousAt.tendsto.comp (clockFit_tendsto w)
  · intro n w
    rw [he]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((P n).norm_approx w) (norm_nonneg _))

end NestedSampling
