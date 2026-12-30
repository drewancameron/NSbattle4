module

public import ParticleSectionFluid

/-! # Overlap of deterministic rank strips

Adjacent geometric radii are separated by at least exp(−H)/N through
the last completed event. The same integrable envelope can therefore
be charged over every strip with a single multiplicity factor.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Growing

variable {H w : ℝ} {n i j : ℕ}

/-- Bound the index separation by the radius separation on a fixed horizon. -/
theorem radius_separation (hH : 0 ≤ H) (hij : i ≤ j)
    (hj : j ≤ NestedSampling.completed n H) :
    (j:ℝ) - i ≤ population n * Real.exp H * (radius n i - radius n j) := by
  have hn : 0 < population n := by unfold population; positivity
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ht : ((j+1:ℕ):ℝ) / population n ≤ H :=
      (div_le_iff₀' hn).mpr ((Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hn.le hH)))
    have he := (inv_radius_le_exp n (j+1)).trans (Real.exp_le_exp.mpr ht)
    have hstep : population n * (radius n j - radius n (j+1)) = radius n (j+1) := by
      rw [show radius n (j+1) = radius n j * (population n / (population n + 1)) from pow_succ _ _]
      field_simp
      ring
    have h1 : 1 ≤ population n * Real.exp H * (radius n j - radius n (j+1)) := by
      rw [mul_right_comm, hstep,mul_comm]
      exact (inv_le_iff_one_le_mul₀ (radius_pos n (j+1))).mp he
    rw [Nat.cast_succ]
    linarith only [ih (Nat.le_of_succ_le hj),h1]

theorem radius_strip_card (hH : 0 ≤ H) (hw : 0 ≤ w) (n : ℕ) (t : ℝ) :
    (((Finset.range (NestedSampling.completed n H)).filter
      (fun i => |t - radius n i| ≤ w)).card : ℝ) ≤
      2 + 2 * population n * Real.exp H * w := by
  let s := (Finset.range (NestedSampling.completed n H)).filter (fun i => |t - radius n i| ≤ w)
  change (s.card : ℝ) ≤ _
  have hn : 0 < population n := by unfold population; positivity
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    let r := s.max' hs
    have hl : l ∈ s := Finset.min'_mem _ _
    have hr : r ∈ s := Finset.max'_mem _ _
    have hlr : l ≤ r := Finset.min'_le _ _ hr
    have hsub : s ⊆ Finset.Icc l r := fun i hi =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi,Finset.le_max' _ _ hi⟩
    have hc : (s.card : ℝ) ≤ (r:ℝ) + 1 - l := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      have h' : (s.card : ℝ) ≤ ((r + 1 - l : ℕ) : ℝ) := Nat.cast_le.mpr h
      rwa [Nat.cast_sub (hlr.trans (Nat.le_succ _)),Nat.cast_succ] at h'
    have hsep := radius_separation hH hlr (Finset.mem_range.mp (Finset.mem_filter.mp hr).1).le
    have hgap : radius n l - radius n r ≤ 2*w := by
      linarith [(abs_le.mp (Finset.mem_filter.mp hl).2).1,
        (abs_le.mp (Finset.mem_filter.mp hr).2).2]
    linarith only [hc,hsep,mul_le_mul_of_nonneg_left hgap
      (show 0 ≤ population n * Real.exp H by positivity)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    positivity

variable {X : Type} [MeasurableSpace X] {π : Measure X} {z E : X → ℝ}

theorem radius_strip_overlap (hz : Measurable z) (hE : Integrable E π)
    (h0 : 0 ≤ E) (hH : 0 ≤ H) (hw : 0 ≤ w) (n : ℕ) :
    (∑ i ∈ Finset.range (NestedSampling.completed n H),
      ∫ x in {x | |z x - radius n i| ≤ w}, E x ∂π) ≤
      (2 + 2 * population n * Real.exp H * w) * (∫ x, E x ∂π) := by
  let A (i : ℕ) := {x | |z x - radius n i| ≤ w}
  have hm (i) : MeasurableSet (A i) :=
    measurableSet_le (continuous_abs.measurable.comp (hz.sub_const _)) measurable_const
  let s := Finset.range (NestedSampling.completed n H)
  change (∑ i ∈ s, ∫ x in A i, E x ∂π) ≤ _
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun i _ => hE.indicator (hm i)),← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hE.indicator (hm i)))
    (hE.const_mul _) fun x => ?_
  change (∑ i ∈ s, if |z x - radius n i| ≤ w then E x else 0) ≤ _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (radius_strip_card hH hw n (z x)) (h0 x)

end ParticleReview.Growing
