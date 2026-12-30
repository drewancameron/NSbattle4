module

public import ParticleSharedLag
public import ParticleSharedBound
public import ParticleSliceWait

/-! # Exponential control of misses by a fixed deadline

After any deletion below the reference rank c, all later deletions
pay at least b. A bounded live mean and the exact telescoping weights
then give a deterministic deadline for a strict hit. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Topology
namespace ParticleReview.Shared
open Menu Pool Location

variable {X : Type}

/-- The score need not be monotone. Only the lower bound on the strict
rank cut is used after the first deletion in that cut. -/
theorem lag_bounded (z L : X → ℝ) {n k j : ℕ} {P : History X n} {δ c b B : ℝ}
    (hδ : 0 < δ) (hpaid : Slice.paid z (fun x => if z x < c then 1 else 0) P k)
    (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B) (hl : ∀ x, z x < c → b ≤ L x)
    (hmono : Antitone (fun i => Pool.cut z (P i).1 (P i).2.1))
    (hkj : k ≤ j) (hgap : B < δ * b * (Real.exp (((j:ℝ) - k) / population n) - 1)) :
    History.gap z L δ n j P < 0 := by
  obtain ⟨r,hr,hpos⟩ := hpaid
  let v := fun i => (P i).1 (victimRank z (P i).1 (P i).2.1)
  have hv : z (v r) < c := by
    by_contra hn
    change 0 < (if z (v r) < c then (1:ℝ) else 0) at hpos
    simp [hn] at hpos
  have hd : (remainingWeight n k - remainingWeight n j) * b ≤ History.deadSum z L n j P := by
    let d := fun i => eventWeight n (i+1) * L (v i)
    have ht : (∑ i ∈ Finset.Ico k j, eventWeight n (i+1)) * b ≤
        ∑ i ∈ Finset.Ico k j, d i := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hl (v i) (lt_of_le_of_lt (hmono (hr.le.trans (Finset.mem_Ico.mp hi).1)) hv))
        (eventWeight_succ_pos _ _).le
    rw [Finset.sum_Ico_eq_sub d hkj,
      Finset.sum_Ico_eq_sub (fun i => eventWeight n (i+1)) hkj,
      sum_eventWeight,sum_eventWeight] at ht
    have hsum : 0 ≤ ∑ i ∈ Finset.range k, d i :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (eventWeight_succ_pos _ _).le (h0 _)
    change _ ≤ ∑ i ∈ Finset.range j, d i
    linarith
  have hlive : History.liveMean L n j P ≤ B := by
    rw [History.liveMean,div_le_iff₀ (by positivity),mul_comm]
    simpa [Label] using Finset.sum_le_sum (s := Finset.univ) (f := fun i => L ((P j).1 i))
      (g := fun _ => B) (fun _ _ => hu _)
  have hweight : remainingWeight n j * Real.exp (((j:ℝ) - k) / population n) =
      remainingWeight n k := by
    unfold remainingWeight population
    rw [← Real.exp_add, ← add_div]
    congr 2
    ring
  have hj : 0 < remainingWeight n j := Real.exp_pos _
  refine sub_neg.mpr ((mul_le_mul_of_nonneg_left hlive hj.le).trans_lt
    (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hd hδ.le)))
  have h := mul_lt_mul_of_pos_left hgap hj
  rw [mul_left_comm (remainingWeight n j),mul_sub,hweight,mul_one] at h
  exact h.trans_eq (by ring)

private theorem round_deadline {δ b B q : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hB : 0 ≤ B) (hq : 0 < q) (n : ℕ) :
    let k := completed n (4/q + 1)
    let j := completed n (4/q + 3 + Real.log (B/(δ*b) + 1))
    population n - q/2*k ≤ -population n ∧ k < j ∧
      B < δ*b * (Real.exp (((j:ℝ)-k)/population n) - 1) := by
  intro k j
  have hN : 1 ≤ population n := by unfold population; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hn := zero_lt_one.trans_le hN
  have hk : population n * (4/q + 1) < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk' : (k:ℝ) ≤ population n * (4/q + 1) := Nat.floor_le (by positivity)
  have hj : population n * (4/q + 3 + Real.log (B/(δ*b) + 1)) < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have hd : Real.log (B/(δ*b) + 1) < ((j:ℝ)-k)/population n := by
    rw [lt_div_iff₀ hn]
    linarith only [hj,hk',hN]
  refine ⟨?_,?_,?_⟩
  · have hu : 4 * population n / q ≤ (k:ℝ) := by
      rw [mul_add,mul_one,← mul_div_assoc,mul_comm (population n) 4] at hk
      linarith only [hk,hN]
    linarith only [(div_le_iff₀ hq).mp hu]
  · have h := lt_of_le_of_lt (Real.log_nonneg (le_add_of_nonneg_left (by positivity)) : 0 ≤ Real.log (B/(δ*b) + 1)) hd
    rw [lt_div_iff₀ hn,zero_mul] at h
    exact_mod_cast sub_pos.mp h
  · rw [← div_lt_iff₀' (mul_pos hδ hb),lt_sub_iff_add_lt]
    exact (Real.log_lt_iff_lt_exp (by positivity)).mp hd

variable {Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q c b B δ : ℝ}

/-- Explicit finite-row miss bound in the labelled history law. -/
theorem deadline_exp (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B) (hb : 0 < b)
    (hl : ∀ x, z x < c → b ≤ L x) (hq : 0 < q)
    (hwait : ∀ n k, Slice.waiting π μ z (fun x => if z x < c then 1 else 0) F n k ≤
      Real.exp (population n - q/2*k))
    (hmono : ∀ n, ∀ᵐ ζ ∂Pool.directLaw π μ n, Antitone (fun i =>
      Pool.cut z (Pool.directHistory z F n ζ i).1 (Pool.directHistory z F n ζ i).2.1))
    (hδ : 0 < δ) (n : ℕ) :
    ((Pool.directLaw π μ n).map (Pool.directHistory z F n)).real
      (Slice.missed z L δ (4/q + 3 + Real.log (B/(δ*b) + 1)) n) ≤ Real.exp (-population n) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  obtain ⟨he,hkj,hgap⟩ := round_deadline hδ hb ((h0 x).trans (hu x)) hq n
  rw [Measure.real,Measure.map_apply (Pool.measurable_directHistory hz hF n)
    (Slice.measurableSet_missed hz hL _ _ _)]
  refine le_trans ?_ ((hwait n (completed n (4/q+1))).trans (Real.exp_le_exp.mpr he))
  unfold Slice.waiting Measure.real
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hmono n] with ζ hζ
  intro hm hp
  exact hm ⟨_,Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hkj),le_rfl,
    lag_bounded z L hδ hp h0 hu hl hζ hkj.le hgap⟩

/-- One fixed nonnegative horizon gives a superpolynomial miss bound. -/
theorem deadline (hz : Measurable z) (hL : Measurable L)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (h0 : ∀ x, 0 ≤ L x) (hu : ∀ x, L x ≤ B) (hb : 0 < b)
    (hl : ∀ x, z x < c → b ≤ L x) (hq : 0 < q)
    (hwait : ∀ n k, Slice.waiting π μ z (fun x => if z x < c then 1 else 0) F n k ≤
      Real.exp (population n - q/2*k))
    (hmono : ∀ n, ∀ᵐ ζ ∂Pool.directLaw π μ n, Antitone (fun i =>
      Pool.cut z (Pool.directHistory z F n ζ i).1 (Pool.directHistory z F n ζ i).2.1))
    (hδ : 0 < δ) : ∃ H : ℝ, 0 ≤ H ∧ Slice.Small π μ z F (Slice.missed z L δ H) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  have hB := (h0 x).trans (hu x)
  have hlog := Real.log_nonneg (show 1 ≤ B/(δ*b) + 1 from le_add_of_nonneg_left (by positivity))
  refine ⟨4/q + 3 + Real.log (B/(δ*b) + 1), by positivity, fun p => ?_⟩
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ => mul_nonneg (by unfold population; positivity)
    measureReal_nonneg) (fun n => mul_le_mul_of_nonneg_left ?_
      (by unfold population; positivity)) ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp hN)
  have h := deadline_exp π μ hz hL hF h0 hu hb hl hq hwait hmono hδ n
  rw [Measure.real,Measure.map_apply (Pool.measurable_directHistory hz hF n)
    (Slice.measurableSet_missed hz hL _ _ _)] at h
  exact h

end ParticleReview.Shared
