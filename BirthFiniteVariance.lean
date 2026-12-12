module

public import BirthVarianceL1
public import BirthVarianceSum

/-! # Birth variance for finite families with different terminal times -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace NestedSampling
variable {d m : ℕ}

private theorem sum_masked_prefix (K : ℕ) (J : Fin m → ℕ) (hJ : ∀ i, J i ≤ K)
    (a : Fin m → ℝ) (q : ℕ → Fin m → Fin m → ℝ) :
    (∑ k ∈ Finset.range K, ∑ i, ∑ j,
      (if k < J i then a i else 0) * (if k < J j then a j else 0) * q k i j) =
      ∑ i, ∑ j, (a i * a j) * ∑ k ∈ Finset.range (min (J i) (J j)), q k i j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let p (k : ℕ) := (if k < J i then a i else 0) * (if k < J j then a j else 0) * q k i j
  calc
    _ = ∑ k ∈ Finset.range (min (J i) (J j)), p k := by
      symm
      apply Finset.sum_subset (Finset.range_mono ((min_le_left ..).trans (hJ i)))
      intro k _ hk
      simp only [Finset.mem_range, lt_min_iff, not_and_or] at hk
      rcases hk with hi | hj
      · simp [p,hi]
      · simp [p,hj]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hi,hj⟩ := lt_min_iff.mp (Finset.mem_range.mp hk)
      simp only [p,ite_eq_left hi,ite_eq_left hj]

private theorem integral_abs_double_sum_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (b : Fin m → ℝ) (Q : Fin m → Fin m → Ω → ℝ) (V : Fin m → Fin m → ℝ)
    (hi : ∀ i j, Integrable (Q i j) μ) :
    (∫ ω, |(∑ i, ∑ j, b i * b j * Q i j ω) - ∑ i, ∑ j, b i * b j * V i j| ∂μ) ≤
      ∑ i, ∑ j, |b i| * |b j| * ∫ ω, |Q i j ω - V i j| ∂μ := by
  let U i j ω := |b i| * |b j| * |Q i j ω - V i j|
  have hU i j : Integrable (U i j) μ := (((hi i j).sub (integrable_const _)).abs).const_mul _
  have hb (ω) : |(∑ i, ∑ j, b i * b j * Q i j ω) - ∑ i, ∑ j, b i * b j * V i j|
      ≤ ∑ i, ∑ j, U i j ω := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro i _
    simpa only [U,abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun j => b i * b j * (Q i j ω - V i j)) Finset.univ)
  have hS i := integrable_finsetSum Finset.univ (fun j _ => hU i j)
  refine (integral_mono_of_nonneg (ae_of_all μ fun _ => abs_nonneg _)
    (integrable_finsetSum Finset.univ (fun i _ => hS i)) (ae_of_all μ hb)).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => hS i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ => hU i j]
  simp only [U,integral_const_mul]

/-- For a finite linear combination of event-time test curves, with each
innovation sum stopped at its own deterministic terminal index, the mean
absolute cell variance discrepancy vanishes and the deterministic variance
sum converges to the integrated cross covariances through the pairwise minima. -/
theorem finite_event_covariance_limits (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (a : Fin m → ℝ) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (bf : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) :
    let D := M.toSamplerData
    let b (n k : ℕ) i := if k < completed n (t i) then a i else 0
    let s (n k : ℕ) := ((k+1:ℕ):ℝ)/population n
    let Q n k i j := (runLaw D n)[birthInnovation D n k (f i (s n k)) *
      birthInnovation D n k (f j (s n k)) | completedFiltration D n k]
    let V n k i j := testCov (fluidLiveMean M (s n k)) (f i (s n k)) (f j (s n k))
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n H), ∫ ω,
      |(∑ i, ∑ j, b n k i * b n k j * Q n k i j ω) -
       ∑ i, ∑ j, b n k i * b n k j * V n k i j| ∂runLaw D n) / population n) atTop (𝓝 0) ∧
    Tendsto (fun n => (∑ k ∈ Finset.range (completed n H), ∑ i, ∑ j,
      b n k i * b n k j * V n k i j) / population n) atTop
      (𝓝 (∑ i, ∑ j, a i * a j * ∫ s in 0..(min (t i) (t j) : ClockInterval H),
        testCov (fluidLiveMean M s) (f i s) (f j s))) := by
  intro D b s Q V
  let μ := runLaw D
  let J (n : ℕ) i := completed n (t i)
  let K n := completed n H
  let E n k i j := ∫ ω, |Q n k i j ω - V n k i j| ∂μ n
  let σ i j := ∫ z in 0..(min (t i) (t j) : ClockInterval H),
    testCov (fluidLiveMean M z) (f i z) (f j z)
  have hm n : Monotone (completed n) := by
    intro x y hxy
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by dsimp [population]; positivity))
  have hJ n i : J n i ≤ K n := hm n (t i).2.2
  have hmin n i j : completed n (min (t i) (t j) : ClockInterval H) = min (J n i) (J n j) :=
    (hm n).map_min
  have hL (i j : Fin m) : Tendsto (fun n => (∑ k ∈ Finset.range (min (J n i) (J n j)),
      E n k i j) / population n) atTop (𝓝 0) := by
    have h := completed_event_covariance_L1 M hH (f i) (f j) (hf i) (hf j) (bf i) (bf j)
      (uf i) (uf j) (min (t i) (t j))
    simpa only [← Nat.cast_add_one, hmin] using h
  have hV i j : Tendsto (fun n => (∑ k ∈ Finset.range (min (J n i) (J n j)), V n k i j)
      / population n) atTop (𝓝 (σ i j)) := by
    apply varianceSum_tendsto_of_bracket D _ (fun n k => Q n k i j) (fun _ _ => integrable_condExp)
      _ _ (hL i j)
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (completedBorelTimeBirthBracketLLN_right M hH (f i) (f j) (hf i) (hf j) (bf i) (bf j) (uf i) (uf j) hε)
      (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    refine ⟨min (t i) (t j), ?_⟩
    rw [hmin]
    exact hω
  have hsum (a' : Fin m → ℝ) (q : ℕ → ℕ → Fin m → Fin m → ℝ) (n : ℕ) :
      (∑ k ∈ Finset.range (K n), ∑ i, ∑ j,
        (if k < J n i then a' i else 0) * (if k < J n j then a' j else 0) * q n k i j) /
        population n = ∑ i, ∑ j, a' i * a' j *
          ((∑ k ∈ Finset.range (min (J n i) (J n j)), q n k i j) / population n) := by
    rw [sum_masked_prefix (K n) (J n) (hJ n)]
    simp only [Finset.sum_div,mul_div_assoc]
  constructor
  · have hlim := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      (hL i j).const_mul (|a i| * |a j|)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero, Finset.sum_const_zero] using hlim)
      (fun n => div_nonneg (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)))
        (by unfold population; positivity))
    intro n
    dsimp only
    rw [← hsum (fun i => |a i|) E n]
    apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
    apply Finset.sum_le_sum
    intro k _
    have hb i : |b n k i| = if k < J n i then |a i| else 0 := by
      change |if k < J n i then a i else 0| = _
      split <;> simp
    simpa only [hb] using integral_abs_double_sum_sub_le (μ n) (b n k) (Q n k) (V n k)
      (fun _ _ => integrable_condExp)
  · have hlim := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
      (hV i j).const_mul (a i * a j)
    exact hlim.congr fun n => (hsum a V n).symm

end NestedSampling
