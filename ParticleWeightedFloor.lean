module

public import ParticleIntrinsicSampler

/-! # A floor for the deleted reciprocal score on a fixed horizon

Every deletion order removes a label of maximal rank, so the deleted
rank dominates the mean rank of the survivors of any order. With the
reciprocal coordinate as rank, the survivor mean tracks half the strict
cut uniformly over the deaths through a fixed horizon. The deleted
reciprocal score therefore stays above a quarter of the terminal cut
simultaneously for every such death and every order, outside an event
of vanishing probability. No assumption is made on the selector. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling Filter Topology
namespace ParticleReview.Intrinsic
open Menu

/-- Every order deletes a label of maximal rank, including on a tie. -/
theorem le_victimRank {E : Type*} (z : E → ℝ) {n : ℕ} (X : Label n → E) (o : OrderCode n)
    (i : Label n) : z (X i) ≤ z (X (victimRank z X o)) := by
  classical
  let σ := decodeOrder n o
  let f := fun j => 1 - z (X (σ j))
  let a := Finset.univ.inf' Finset.univ_nonempty f
  let ties := Finset.univ.filter (fun j => f j = a)
  have h : ties.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, he.symm⟩⟩
  have hm : f (ties.min' h) = a := (Finset.mem_filter.mp (Finset.min'_mem ties h)).2
  have hi : a ≤ f (σ.symm i) := Finset.inf'_le f (Finset.mem_univ _)
  have hv : victimRank z X o = σ (ties.min' h) := rfl
  have hle : 1 - z (X (σ (ties.min' h))) ≤ 1 - z (X (σ (σ.symm i))) := hm.trans_le hi
  rw [Equiv.apply_symm_apply] at hle
  rw [hv]
  linarith only [hle]

/-- The survivor mean of the rank under one order is at most the deleted
rank under any other order. -/
theorem physicalMean_le_victimRank {E : Type*} (z : E → ℝ) {n : ℕ} (X : Label n → E)
    (o o' : OrderCode n) : physicalMean z z X o ≤ z (X (victimRank z X o')) := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  rw [physicalMean,div_le_iff₀ hn]
  calc (∑ j : Fin (n+1), z (X ((victimRank z X o).succAbove j)))
      ≤ ∑ _j : Fin (n+1), z (X (victimRank z X o')) :=
        Finset.sum_le_sum fun j _ => le_victimRank z X o' _
    _ = z (X (victimRank z X o')) * ((n:ℝ) + 1) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring

/-- Through a fixed horizon, the deleted reciprocal score of every death
under every order exceeds a quarter of the terminal cut with probability
tending to one. -/
theorem weighted_floor {Y : Type*} [MeasurableSpace Y] [MeasurableEq (ℝ × Y)]
    {ν : Measure Y} [IsProbabilityMeasure ν] {m : ℕ} {hm : 0 < m} (D : Run ν down hm)
    (C : Selector (ℝ × Y) Mix.Weight) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => (targetLaw (Plateau.witness m hm) (prior ν) n).real
      {ζ | ∃ k ≤ completed n H, ∃ o : OrderCode n,
        let X := D.mixed.targetLive C n ζ k
        down (X (victimRank down X o)) < r H / 4}) atTop (𝓝 0) := by
  have hr : 0 < r H := Real.exp_pos _
  have hi : Integrable (down (Y := Y)) (prior ν) :=
    .of_bound measurable_down.aestronglyMeasurable 1 (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (down_mem p).1]
      exact (down_mem p).2)
  have ht := D.mix_physicalMean_uniform C hH measurable_down hi (r H / 8) (by positivity)
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => measureReal_nonneg) fun n => ?_
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ζ ⟨k,hk,o,h⟩
  refine ⟨k,hk,?_⟩
  have hN : 0 < population n := by unfold population; positivity
  have hkH : (k:ℝ) / population n ≤ H := by
    rw [div_le_iff₀' hN]
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hN.le hH))
  have hk0 : 0 ≤ (k:ℝ) / population n := div_nonneg (Nat.cast_nonneg _) hN.le
  have hc : r H ≤ r ((k:ℝ) / population n) := Real.exp_le_exp.mpr (neg_le_neg hkH)
  have hp := physicalMean_le_victimRank down (D.mixed.targetLive C n ζ k) (ζ.2 k).1 o
  have hlt : down (D.mixed.targetLive C n ζ k
      (victimRank down (D.mixed.targetLive C n ζ k) o)) < r H / 4 := h
  rw [rank_mean measurable_down (down_map ν) hk0,abs_sub_comm]
  exact lt_of_lt_of_le (by linarith only [hp,hlt,hc,hr]) (le_abs_self _)

end ParticleReview.Intrinsic
