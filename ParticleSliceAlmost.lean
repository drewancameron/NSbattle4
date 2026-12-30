module

public import ParticleSliceWait
public import ParticleSliceDrift

/-! # Almost sure stopping at fixed population size

The waiting bound concerns the first positive deletion. The later time
to a strict hit is finite pathwise once that deletion has occurred.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology Set
namespace ParticleReview.Slice
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {q : ℝ} {S : Set X}

structure Reaches (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z L : X → ℝ) (F : ℝ → X → Ω → X) (q : ℝ) : Prop where
  summable : ∀ n, Summable (waiting π μ z L F n)
  bound : ∀ n, (∑' k, waiting π μ z L F n k) ≤ (population n + 1) / q
  hits : ∀ n, ∀ᵐ ζ ∂directLaw π μ n, ∀ δ : ℝ, 0 < δ → directIndex z F L δ n ζ ≠ 0

theorem reaches (hz : Measurable z) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hS : MeasurableSet S) (hinit : ∀ᵐ x ∂π, x ∈ S)
    (hpos : ∀ v x, v ∈ S → x ∈ S → z x ≤ z v → ∀ᵐ y ∂μ.map (F (z v) x), y ∈ S)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : ∀ v x, v ∈ S → ¬0 < L v → z x ≤ z v →
      q ≤ ∫ y, if 0 < L y then (1:ℝ) else 0 ∂μ.map (F (z v) x)) :
    Reaches π μ z L F q := by
  obtain ⟨B,hb⟩ := hb
  have hsum (n m : ℕ) : ∑ k ∈ Finset.range m, waiting π μ z L F n k ≤
      (population n + 1) / q := by
    have hs : q * ∑ k ∈ Finset.range m, waiting π μ z L F n k ≤ expected π μ z L F n m := by
      induction m with
      | zero =>
        rw [Finset.sum_range_zero,mul_zero]
        exact integral_nonneg fun _ => potential_nonneg _ _ _
      | succ k ih =>
        rw [Finset.sum_range_succ,mul_add]
        exact (add_le_add_left ih _).trans (expected_increment π μ hz hL hF hq1 hd
          (valid_cloud π μ hz hS hF hinit hpos n k))
    rw [le_div_iff₀ hq,mul_comm]
    apply (hs.trans (le_abs_self _)).trans
    have he : ∀ᵐ ζ ∂directLaw π μ n, ‖potential z L (past z F m ζ)‖ ≤ population n + 1 :=
      ae_of_all _ fun ζ => by
        rw [Real.norm_eq_abs,abs_of_nonneg (potential_nonneg _ _ _)]
        exact potential_le _ _ _
    simpa [expected] using norm_integral_le_of_norm_le_const he
  have hn (n k : ℕ) : 0 ≤ waiting π μ z L F n k := measureReal_nonneg
  have hsm (n : ℕ) := summable_of_sum_range_le (hn n) (hsum n)
  refine ⟨hsm,fun n => (hsm n).tsum_le_of_sum_range_le (hsum n),fun n => ?_⟩
  have ha : ∀ᵐ ζ ∂directLaw π μ n, ∃ k, paid z L (directHistory z F n ζ) k := by
    rw [ae_iff,← measureReal_eq_zero_iff]
    exact le_antisymm (ge_of_tendsto (hsm n).tendsto_atTop_zero (Eventually.of_forall fun k =>
      measureReal_mono (fun _ he hp => he ⟨k,hp⟩))) measureReal_nonneg
  filter_upwards [ha] with ζ hζ
  obtain ⟨k,hk⟩ := hζ
  exact fun _ hδ => paid_hit h0 hb hδ hk

theorem exact_reaches (hz : Measurable z) (hu : π.map z = unitDraw) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hd : ∀ a x, 0 < a → z x ≤ a → μ.map (F a x) = Slice.exact π z a x) :
    Reaches π μ z L F q := by
  refine reaches hz hL h0 hb hF (measurableSet_lt measurable_const hz) (rank_pos hz hu) ?_ hq hq1 ?_
  · intro v x hv _ hx
    have ha : 0 < z v := hv
    rw [hd _ x ha hx]
    exact exact_rank_pos hz hu ha x
  · intro v x hv _ hx
    have ha : 0 < z v := hv
    rw [hd _ x ha hx]
    exact exact_drift hz hu hL hq hq1 hs ha x

end ParticleReview.Slice
