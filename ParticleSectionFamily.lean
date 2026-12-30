module

public import ParticleSectionTail
public import ParticleSectionWealth

/-! # A variance-sensitive source bound through a finite horizon

Use the same historical sum of squared marks in the exponential and
the family estimate. The maximal bound costs no factor for event time.
The family and its second moment bound are fixed before the row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp log sqrt)
namespace ParticleReview.Growing
open Pool

private theorem chooseTilt {B a : ℝ} (hb : 0 ≤ B) (ha : 0 < a) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧ a ≤ u * (2 * sqrt (B*a) + 4*a) - u^2 * B := by
  let x := sqrt (B*a)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx' : x^2 = B*a := Real.sq_sqrt (by positivity)
  have hp : 0 < x+2*a := by positivity
  refine ⟨a/(x+2*a), by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  have he : a/(x+2*a) * (2*x+4*a) = 2*a := by field_simp; ring
  have hu : (a/(x+2*a))^2 * B ≤ a := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      a^2 * B = a * x^2 := by rw [hx']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx (by linarith : x ≤ x+2*a) 2) ha.le
  rw [show sqrt (B*a) = x from rfl, he]
  linarith

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {s t a : ℝ}

/-- An enlarged log-cardinality budget is allowed. -/
theorem source_family_bound (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q)
    (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (n k : ℕ) {ι : Type} [Fintype ι] [Nonempty ι]
    (g : ι → X → ℝ) (hg : ∀ i, Measurable (g i)) (hb : ∀ i x, |g i x| ≤ 1)
    (hs : 0 ≤ s) (hi : ∀ i, (∫ x, g i x ^ 2 ∂π) ≤ s^2)
    (ht : 0 < t) (ha : log (Fintype.card ι) + t ≤ a) :
    let B := (1+2/(n+1:ℝ)*2)^k * (2 * population n * s + a)
    (directLaw π μ n).real {ζ | ∃ j ≤ k, ∃ i,
      2 * sqrt (B*a) + 4*a ≤ |source π μ z F (g i) j ζ|} ≤ 3 * exp (-t) := by
  intro B
  let P := directLaw π μ n
  have hp : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha' : 0 < a := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Real.log_nonneg hp) ht) ha
  have hB : 0 ≤ B := by unfold B population; positivity
  obtain ⟨u,hu,hu',hut⟩ := chooseTilt hB ha'
  let R (i : ι) (j : ℕ) (ζ : DirectNoise X Ω n) :=
    recordSum z (fun x => g i x ^ 2) (Slice.past z F j ζ)
  let E : Set (DirectNoise X Ω n) := {ζ | ∃ j ≤ k, ∃ i, B ≤ R i j ζ}
  have he : P.real E ≤ exp (-t) := by
    have hh := historical_family_confidence μ h Real.HolderConjugate.two_two hz hF hl n k
      (fun i x => g i x ^ 2) (fun i => (hg i).pow_const _) (fun _ _ => sq_nonneg _)
      (fun i x => by nlinarith [sq_abs (g i x),abs_nonneg (g i x),hb i x]) hs
      (fun i => by simpa using hi i) t
    apply le_trans (measureReal_mono ?_) hh
    rintro ζ ⟨j,hj,i,hi'⟩
    exact ⟨j,hj,i,le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hi'⟩
  let A (v : ℝ) (i : ι) : Set (DirectNoise X Ω n) := {ζ | ∃ j ≤ k,
    a ≤ v * source π μ z F (g i) j ζ - v^2 * R i j ζ}
  have hc (v : ℝ) (hv : |v| ≤ 1/2) : P.real (⋃ i, A v i) ≤ exp (-t) := by
    refine le_trans (measureReal_iUnion_fintype_le _) (le_trans
      (Finset.sum_le_sum fun i _ => source_crossing π μ hz hF n k (hg i) (hb i) hv a) ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = exp (log (Fintype.card ι) + -a) := by
        rw [Real.exp_add, Real.exp_log (by linarith : (0:ℝ) < Fintype.card ι)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hu₁ : |u| ≤ 1/2 := by rwa [abs_of_pos hu]
  refine (measureReal_mono (μ := P) (s₂ := E ∪ ((⋃ i, A u i) ∪ ⋃ i, A (-u) i)) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add he ((measureReal_union_le _ _).trans
      (add_le_add (hc u hu₁) (hc (-u) (by rwa [abs_neg]))))).trans_eq (by ring)))
  rintro ζ ⟨j,hj,i,hi'⟩
  by_cases hR : B ≤ R i j ζ
  · exact .inl ⟨j,hj,i,hR⟩
  have hl' := mul_le_mul_of_nonneg_left hi' hu.le
  have hr := mul_le_mul_of_nonneg_left (not_le.mp hR).le (sq_nonneg u)
  have hm := hut.trans (sub_le_sub hl' hr)
  right
  rcases le_total 0 (source π μ z F (g i) j ζ) with h0|h0
  · rw [abs_of_nonneg h0] at hm
    exact .inl (mem_iUnion.mpr ⟨i,j,hj,hm⟩)
  · rw [abs_of_nonpos h0,mul_neg,← neg_mul] at hm
    exact .inr (mem_iUnion.mpr ⟨i,j,hj,by simpa only [neg_sq] using hm⟩)

end ParticleReview.Growing
