module

public import ParticleSectionWords
public import ParticleSectionNoiseTail

/-! # Simultaneous bounds for the finite family of section words

Each letter adds log(N²+1) to the logarithm of the number of tests.
The threshold increases by R per letter, paying for this growth at
tilt u. One further R gives the same tail at every depth.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open Real (exp log exp_nat_mul exp_log exp_add exp_le_exp)
namespace ParticleReview.Growing
open Pool

private theorem union_le_card {A I : Type} [MeasurableSpace A] [Fintype I]
    (η : Measure A) [IsFiniteMeasure η] (E : I → Set A) {b : ℝ}
    (h : ∀ i, η.real (E i) ≤ b) :
    η.real (⋃ i, E i) ≤ Fintype.card I * b := by
  refine (measureReal_iUnion_fintype_le E).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp [nsmul_eq_mul]

private theorem word_cost (n j k d : ℕ) (hj : j ≤ k) {u R : ℝ}
    (hR : log (population n ^ 2 + 1) ≤ u * R) :
    (Fintype.card (SectionWord n d) : ℝ) *
        (2 * exp ((population n + j) * u^2 - u * ((d+1 : ℝ) * R))) ≤
      4 * exp ((population n + k) * u^2 - u * R) := by
  have hc : (Fintype.card (SectionWord n d) : ℝ) =
      2 * exp (d * log (population n ^ 2 + 1)) := by
    rw [exp_nat_mul, exp_log (by positivity)]
    simp [SectionWord, SectionCell, population]
  rw [hc, mul_mul_mul_comm, ← exp_add, show (2:ℝ) * 2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ) ≤ k) (sq_nonneg u)
  linarith

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f : X → ℝ} {F : ℝ → X → Ω → X} {u R : ℝ}

theorem quiet_tail (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (n k : ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hR : log (population n ^ 2 + 1) ≤ u * R) :
    (directLaw π μ n).real {ζ | ¬ Quiet π μ D Q z F f n k R ζ} ≤
      4 * (k+1 : ℝ) * (k+2 : ℝ) * exp ((population n + k) * u^2 - u*R) := by
  let E (j : Fin (k+1)) (d : Fin (k+2)) (w : SectionWord n d) : Set (DirectNoise X Ω n) :=
    {ζ | (d.val+1 : ℝ) * R ≤ |source π μ z F (wordStep D Q z f w) j ζ|}
  let B := 4 * exp ((population n + k) * u^2 - u * R)
  have he (j : Fin (k+1)) (d : Fin (k+2)) :
      (directLaw π μ n).real (⋃ w, E j d w) ≤ B := by
    refine le_trans (union_le_card _ _ ?_) (word_cost n j k d (Nat.le_of_lt_succ j.isLt) hR)
    intro w
    obtain ⟨hm,ht⟩ := wordStep_unit D Q hz hf hb w
    exact source_tail π μ hz hF n j hm ht hu hu' _
  have hd (j : Fin (k+1)) :
      (directLaw π μ n).real (⋃ d, ⋃ w, E j d w) ≤ (Fintype.card (Fin (k+2)) : ℝ) * B :=
    union_le_card _ _ (he j)
  refine (measureReal_mono (s₂ := ⋃ j, ⋃ d, ⋃ w, E j d w) ?_).trans
    ((union_le_card _ _ hd).trans_eq ?_)
  · intro ζ hζ
    by_contra hn
    apply hζ
    intro j d hj hd' w
    by_contra h
    exact hn (mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,
      mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd'⟩,mem_iUnion.mpr ⟨w,le_of_not_ge h⟩⟩⟩)
  · simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, B]
    ring

end ParticleReview.Growing
