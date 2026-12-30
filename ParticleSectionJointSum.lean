module

public import ParticleSectionResponse

/-! # Linearity of the direct section report in the mark

A finite linear combination of bounded measurable marks is again a
bounded measurable mark. On every stream and at every event index the
scaled report of the combination is the same combination of the scaled
reports. The direct history and the index stay fixed, so this holds
pathwise. This gives the report identity used in the Cramér–Wold argument.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Location

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

theorem sectionMark_sum {p : ℕ} {f : Fin p → X → ℝ} (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) (a : Fin p → ℝ) :
    Measurable (fun x => ∑ i, a i * f i x) ∧ ∃ C : ℝ, ∀ x, |∑ i, a i * f i x| ≤ C := by
  choose C hC using bf
  refine ⟨Finset.measurable_fun_sum _ fun i _ => (hf i).const_mul (a i),
    ∑ i, |a i| * C i, fun x => ?_⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC i x) (abs_nonneg _)

omit [MeasurableSpace Ω] in
theorem sectionReport_sum (π : Measure X) [IsProbabilityMeasure π] (z : X → ℝ)
    (F : ℝ → X → Ω → X) {p : ℕ} {f : Fin p → X → ℝ} (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |f i x| ≤ C) (a : Fin p → ℝ) {n : ℕ} (j : ℕ)
    (ζ : DirectNoise X Ω n) :
    sectionReport π z F (fun x => ∑ i, a i * f i x) j ζ =
      ∑ i, a i * sectionReport π z F (f i) j ζ := by
  have hi (i : Fin p) : Integrable (fun x => a i * f i x) π := by
    obtain ⟨C,hC⟩ := bf i
    exact (Integrable.of_bound (hf i).aestronglyMeasurable C (ae_of_all _ hC)).const_mul _
  have hI : ∫ x, ∑ i, a i * f i x ∂π = ∑ i, a i * ∫ x, f i x ∂π := by
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hd (ξ : History X n) :
      History.deadSum z (fun x => ∑ i, a i * f i x) n j ξ =
        ∑ i, a i * History.deadSum z (f i) n j ξ := by
    unfold History.deadSum
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hl (ξ : History X n) :
      History.liveMean (fun x => ∑ i, a i * f i x) n j ξ =
        ∑ i, a i * History.liveMean (f i) n j ξ := by
    unfold History.liveMean
    rw [Finset.sum_comm,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum,mul_div_assoc]
  simp only [sectionReport,History.total,hd,hl,hI,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ParticleReview.Growing
