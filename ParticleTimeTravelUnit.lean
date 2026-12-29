module

public import ParticleTimeSeparationChain

/-! # From a chain estimate to the unit ball bound

The last point may have a vacuous set of later inequalities. Choose an
arbitrary unit vector in that case if the supplied normal is zero.
Every single deficit on the unit ball is at most three.
-/

@[expose] public section
noncomputable section
open NestedSampling Finset
open scoped RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ}

private theorem travel_unit_normal (hd : 0 < d) {x : ℕ → Point d} {m i : ℕ} {u : ℝ}
    (hu : 0 < u) (v : Point d) (hv : ‖v‖ ≤ 1)
    (hs : ∀ j, i < j → j < m → ⟪v,x j⟫ ≤ ⟪v,x i⟫ - u) :
    ∃ n : Point d, ‖n‖ = 1 ∧ ∀ j, i < j → j < m → u ≤ ⟪n,x i - x j⟫ := by
  by_cases h : v = 0
  · let k : Fin d := ⟨0,hd⟩
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    refine ⟨b k,b.orthonormal.1 k,fun j hj hm => ?_⟩
    have hh := hs j hj hm
    rw [h,inner_zero_left,inner_zero_left] at hh
    linarith
  have hp := norm_pos_iff.mpr h
  refine ⟨‖v‖⁻¹ • v,?_,fun j hj hm => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  rw [real_inner_smul_left,le_inv_mul_iff₀ hp,inner_sub_right]
  linarith only [hs j hj hm,mul_le_of_le_one_left hu.le hv]

theorem time_travel_unit (hd : 0 < d) {L B : ℝ}
    (hc : ∀ C : SeparationChain d, C.η = 0 →
      C.t C.r-C.t C.l ≤ L * C.mass C.l C.r → C.mass C.l C.r ≤ B*C.H)
    (hb : 0 ≤ B) : TimeSeparationAggregate d L (3*B) := by
  intro m x u w hx hu hw hs hn hsum
  by_cases hm : m = 0
  · rw [hm,range_zero,sum_empty]
    positivity
  have hnorm (i : ℕ) : ∃ v : Point d, i < m → 0 < u i →
      ‖v‖ = 1 ∧ ∀ j, i < j → j < m → u i ≤ ⟪v,x i - x j⟫ := by
    by_cases he : i < m ∧ 0 < u i
    · obtain ⟨v,hv,h⟩ := hn i he.1 he.2
      obtain ⟨n,hn'⟩ := travel_unit_normal hd he.2 v hv h
      exact ⟨n,fun _ _ => hn'⟩
    exact ⟨0,fun hi hi' => (he ⟨hi,hi'⟩).elim⟩
  choose n hn' using hnorm
  let t := fun j => ∑ i ∈ range j, max (w i) 0
  have hmono : Monotone t := monotone_nat_of_le_succ fun i => by
    unfold t
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (le_max_right _ _)
  have hstep (i j : ℕ) (hij : i ≤ j) (hj : j < m) :
      ‖x i - x j‖ ≤ t j - t i := by
    rw [norm_sub_rev,← sum_Ico_sub x hij]
    unfold t
    rw [← sum_Ico_eq_sub _ hij]
    refine (norm_sum_le ..).trans (sum_le_sum fun k hk => ?_)
    exact (hs k (by have := (mem_Ico.mp hk).2; omega)).trans (le_max_left _ _)
  let C : SeparationChain d := {
    l := 0, r := m, ne := Nat.pos_of_ne_zero hm, x := x, n := n, u := u, t := t
    H := 3, η := 0, hH := by norm_num
    hη := le_rfl
    mono := hmono
    nonneg := fun i hi => (hu i (mem_Ico.mp hi).2).1
    unit := fun i hi h => (hn' i (mem_Ico.mp hi).2 h).1
    travel := fun i _ j hj hij => hstep i j hij (mem_Ico.mp hj).2
    support := fun i hi h j hj hij => by
      rw [zero_mul,sub_zero]
      exact (hn' i (mem_Ico.mp hi).2 h).2 j hij (mem_Ico.mp hj).2
    bound := fun i hi h p hp => by
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (n i) (x p - x i)
      rw [Real.norm_eq_abs,(hn' i (mem_Ico.mp hi).2 h).1,one_mul] at h1
      have hi' := (mem_Ico.mp hi).2
      linarith only [(le_abs_self _).trans h1,norm_sub_le (x p) (x i),
        hx p (mem_Ico.mp hp).2,hx i hi',(hu i hi').2] }
  have hmass : C.mass C.l C.r = ∑ i ∈ range m, u i := by
    change (∑ i ∈ Ico 0 m, u i) = _
    rw [range_eq_Ico]
  have htime : C.t C.r - C.t C.l = ∑ i ∈ range m, w i := by
    change t m - t 0 = _
    unfold t
    rw [range_zero,sum_empty,sub_zero]
    exact sum_congr rfl fun i hi => max_eq_left (hw i (mem_range.mp hi))
  rw [← hmass,mul_comm]
  exact hc C rfl (by rwa [htime,hmass])

end ParticleReview.Shrinking
