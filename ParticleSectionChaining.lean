module

public import ParticleSectionDyadic
public import ParticleSectionSeries
public import ParticleSectionLevel

/-! # Chaining the dyadic levels through the original section grid

Each final word determines a rounded word at every depth. Outside the two
exceptional events for the predecessor and the increment, the triangle
inequality adds their thresholds. No measurability of the suprema is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace ParticleReview.Growing

variable {Ω : Type} [MeasurableSpace Ω]

/-- A deterministic triangle inequality and the corresponding outer union bound. -/
private theorem chain_extend (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Type} (A B : X → Ω → ℝ) {a b c e : ℝ}
    (ha : P.real {ζ | ∃ x, a < |A x ζ|} ≤ c)
    (hb : P.real {ζ | ∃ x, b < |B x ζ - A x ζ|} ≤ e) :
    P.real {ζ | ∃ x, a+b < |B x ζ|} ≤ c+e := by
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add ha hb))
  rintro ζ ⟨x,hx⟩
  by_cases h : a < |A x ζ|
  · exact .inl ⟨x,h⟩
  refine .inr ⟨x,lt_of_not_ge fun h' => hx.not_ge ?_⟩
  calc
    |B x ζ| = |A x ζ + (B x ζ - A x ζ)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add (le_of_not_gt h) h')

/-- A single tail estimate for every original word and every event index.
The last increment returns from the deepest dyadic level to the original cuts. -/
theorem dyadic_chain (P : Measure Ω) [IsProbabilityMeasure P] (n k d : ℕ) (H v : ℝ)
    (Y : Bool → (Fin d → ℝ) → ℕ → Ω → ℝ)
    (h0 : P.real {ζ | ∃ j ≤ k, ∃ b : Bool, ∃ a : Fin d → Dyadic 0,
      2 * chainLevel n d 0 H v < |Y b (dyadicPoint ∘ a) j ζ|} ≤
        3 * Real.exp (-(v+d+0+1)))
    (hs : ∀ l : ℕ, P.real {ζ | ∃ j ≤ k, ∃ b : Bool, ∃ a : Fin d → Dyadic (l+1),
      2 * chainLevel n d (l+1) H v <
        |Y b (dyadicPoint ∘ a) j ζ - Y b (dyadicPoint ∘ dyadicParent ∘ a) j ζ|} ≤
        3 * Real.exp (-(v+d+((l+1:ℕ):ℝ)+1)))
    (hf : P.real {ζ | ∃ j ≤ k, ∃ b : Bool, ∃ a : Fin d → SectionCell n,
      2 * chainLevel n d (dyadicDepth n + 1) H v <
        |Y b (leftEdge ∘ a) j ζ -
          Y b (dyadicPoint ∘ toDyadic (dyadicDepth n) ∘ leftEdge ∘ a) j ζ|} ≤
        3 * Real.exp (-(v+d+((dyadicDepth n + 1:ℕ):ℝ)+1))) :
    P.real {ζ | ∃ j ≤ k, ∃ b : Bool, ∃ a : Fin d → SectionCell n,
      (∑ l ∈ Finset.range (dyadicDepth n + 2), 2 * chainLevel n d l H v) <
        |Y b (leftEdge ∘ a) j ζ|} ≤ 6 * Real.exp (-(v+d)) := by
  let I := Fin (k+1) × Bool × (Fin d → SectionCell n)
  let Z (x : I) := Y x.2.1 (leftEdge ∘ x.2.2) x.1.val
  let R (l : ℕ) (x : I) := Y x.2.1 (dyadicPoint ∘ toDyadic l ∘ leftEdge ∘ x.2.2) x.1.val
  let u (l : ℕ) := 2 * chainLevel n d l H v
  let p (l : ℕ) := 3 * Real.exp (-(v+d+l+1))
  have rounded (l : ℕ) : P.real {ζ | ∃ x : I,
      (∑ i ∈ Finset.range (l+1), u i) < |R l x ζ|} ≤ ∑ i ∈ Finset.range (l+1), p i := by
    induction l with
    | zero =>
      simp only [zero_add,Finset.sum_range_one]
      refine (measureReal_mono ?_).trans (h0.trans_eq (by simp [p]))
      rintro ζ ⟨x,hx⟩
      exact ⟨x.1.val,Nat.le_of_lt_succ x.1.isLt,x.2.1,toDyadic 0 ∘ leftEdge ∘ x.2.2,hx⟩
    | succ l ih =>
      rw [Finset.sum_range_succ _ (l+1),Finset.sum_range_succ p (l+1)]
      refine chain_extend P (R l) (R (l+1)) ih ((measureReal_mono ?_).trans (hs l))
      rintro ζ ⟨x,hx⟩
      refine ⟨x.1.val,Nat.le_of_lt_succ x.1.isLt,x.2.1,
        toDyadic (l+1) ∘ leftEdge ∘ x.2.2,?_⟩
      have he : dyadicParent ∘ toDyadic (l+1) ∘ leftEdge ∘ x.2.2 =
          toDyadic l ∘ leftEdge ∘ x.2.2 :=
        funext fun i => parent_toDyadic (leftEdge_mem_unit (x.2.2 i)) l
      rw [he]
      exact hx
  let D := dyadicDepth n
  have final : P.real {ζ | ∃ x : I, (∑ i ∈ Finset.range (D+2), u i) < |Z x ζ|} ≤
      ∑ i ∈ Finset.range (D+2), p i := by
    rw [Finset.sum_range_succ _ (D+1),Finset.sum_range_succ p (D+1)]
    refine chain_extend P (R D) Z (rounded D) ((measureReal_mono ?_).trans hf)
    rintro ζ ⟨x,hx⟩
    exact ⟨x.1.val,Nat.le_of_lt_succ x.1.isLt,x.2.1,x.2.2,hx⟩
  refine (measureReal_mono ?_).trans (final.trans ?_)
  · rintro ζ ⟨j,hj,b,a,hx⟩
    exact ⟨(⟨j,Nat.lt_succ_of_le hj⟩,b,a),hx⟩
  · calc
      _ ≤ ∑ i ∈ Finset.range (D+2), 3 * Real.exp (-(v+d)) * Real.exp (-(i:ℝ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_assoc,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (chainFailures _) (by positivity)).trans_eq (by ring)

end ParticleReview.Growing
