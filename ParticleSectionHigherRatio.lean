module

public import ParticleSectionMeanSquareValue
import all ParticleSectionMeanSquareRatio

/-! # Higher moments of a reported coordinate from those of totals

On every stream the scaled coordinate is at most twice the absolute scaled
total of its effective mark plus a constant times the absolute scaled
total of the score. When the empirical denominator is within half the
prior mean, the ratio multiplier is at most two. Otherwise the bounded
history statistic times the root population is controlled by the scaled
denominator error itself, including the zero fallback. No tail estimate
for the denominator is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X}

omit [MeasurableSpace Ω] in
/-- Within half the prior mean of the denominator, the coordinate differs
from the scaled total of its effective mark by at most that total. -/
private theorem coordinate_good (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hd : 0 < ∫ x, L x ∂π) (q : SectionCoordinate X) {n : ℕ} (j : ℕ)
    (ζ : DirectNoise X Ω n)
    (ht : |History.total z L n j (directHistory z F n ζ) - ∫ x, L x ∂π| <
      (∫ x, L x ∂π) / 2) :
    |q.value π z L j (directHistory z F n ζ)| ≤
      2 * |sectionReport π z F (q.effective π L) j ζ| := by
  let A := sectionReport π z F (q.effective π L) j ζ
  have hb : |q.value π z L j (directHistory z F n ζ) - A| ≤ 1 * |A| :=
    effective_good hL bL hd q one_pos le_rfl j ζ (by rwa [one_mul])
  have h := abs_sub_le (q.value π z L j (directHistory z F n ζ)) A 0
  rw [sub_zero,sub_zero] at h
  exact h.trans ((add_le_add hb le_rfl).trans_eq (by unfold A; ring))

omit [MeasurableSpace Ω] in
/-- The pointwise majorant on every stream and at every index. -/
private theorem coordinate_majorant (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (h0 : ∀ x, 0 ≤ L x) (hd : 0 < ∫ x, L x ∂π) (q : SectionCoordinate X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n j : ℕ) (ζ : DirectNoise X Ω n),
      |q.value π z L j (directHistory z F n ζ)| ≤
        2 * |sectionReport π z F (q.effective π L) j ζ| +
          K * |sectionReport π z F L j ζ| := by
  obtain ⟨C,hC⟩ := q.statistic_bound z h0
  let d := ∫ x, L x ∂π
  let B := |C| + |q.centre π L|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨B * (2 / d),mul_nonneg hB (div_nonneg zero_le_two hd.le),fun n j ζ => ?_⟩
  let t := History.total z L n j (directHistory z F n ζ)
  by_cases hg : |t - d| < d / 2
  · exact (coordinate_good hL bL hd q j ζ hg).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB (div_nonneg zero_le_two hd.le))
        (abs_nonneg _)))
  have h1 : 1 ≤ 2 / d * |t - d| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith [not_lt.mp hg]
  have hs := Real.sqrt_nonneg (population n)
  have hR : |sectionReport π z F L j ζ| = Real.sqrt (population n) * |t - d| := by
    unfold sectionReport
    rw [abs_mul,abs_of_nonneg hs]
  calc |q.value π z L j (directHistory z F n ζ)|
      = Real.sqrt (population n) *
          |q.statistic z L j (directHistory z F n ζ) - q.centre π L| := by
        rw [q.value_eq,abs_mul,abs_of_nonneg hs]
    _ ≤ Real.sqrt (population n) * B :=
        mul_le_mul_of_nonneg_left ((abs_sub ..).trans
          (add_le_add ((hC n j _).trans (le_abs_self C)) le_rfl)) hs
    _ ≤ Real.sqrt (population n) * B * (2 / d * |t - d|) :=
        le_mul_of_one_le_right (mul_nonneg hs hB) h1
    _ = B * (2 / d) * |sectionReport π z F L j ζ| := by
        rw [hR]
        ring
    _ ≤ 2 * |sectionReport π z F (q.effective π L) j ζ| +
          B * (2 / d) * |sectionReport π z F L j ζ| :=
        le_add_of_nonneg_left (mul_nonneg zero_le_two (abs_nonneg _))

/-- Uniform bounds of one positive integer order for the scaled totals of
all bounded measurable marks give the same order for every total or
posterior coordinate at the same measurable index. The posterior case
uses the totals of the normalised contrast and of the score. -/
theorem SectionRun.coordinate_lp_of_total (S : SectionRun π μ ν D Q z F)
    (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (h0 : ∀ x, 0 ≤ L x) (hd : 0 < ∫ x, L x ∂π)
    {J : ∀ n, DirectNoise X Ω n → ℕ}
    (hm : ∀ n, Measurable (J n)) (p : ℕ) (hp : 0 < p)
    (ht : ∀ {f : X → ℝ}, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∃ C : ℝ, ∀ n, MemLp (fun ζ => sectionReport π z F f (J n ζ) ζ) p (directLaw π μ n) ∧
        lpNorm (fun ζ => sectionReport π z F f (J n ζ) ζ) p (directLaw π μ n) ≤ C)
    (q : SectionCoordinate X) :
    ∃ C : ℝ, ∀ n,
      MemLp (fun ζ => q.value π z L (J n ζ) (directHistory z F n ζ)) p (directLaw π μ n) ∧
      lpNorm (fun ζ => q.value π z L (J n ζ) (directHistory z F n ζ)) p (directLaw π μ n) ≤
        C := by
  obtain ⟨K,hK,hmaj⟩ := coordinate_majorant (π := π) (z := z) (F := F) hL bL h0 hd q
  obtain ⟨CA,hCA⟩ := ht (q.measurable_effective π hL) (q.bounded_effective π bL)
  obtain ⟨CL,hCL⟩ := ht hL bL
  refine ⟨2 * CA + K * CL,fun n => ?_⟩
  let ρ := directLaw π μ n
  let A : DirectNoise X Ω n → ℝ := fun ζ => sectionReport π z F (q.effective π L) (J n ζ) ζ
  let R : DirectNoise X Ω n → ℝ := fun ζ => sectionReport π z F L (J n ζ) ζ
  let V : DirectNoise X Ω n → ℝ := fun ζ => q.value π z L (J n ζ) (directHistory z F n ζ)
  have hA : MemLp A p ρ := (hCA n).1
  have hR : MemLp R p ρ := (hCL n).1
  have hgA : MemLp (fun ζ => |A ζ|) p ρ := hA.abs
  have hgR : MemLp (fun ζ => |R ζ|) p ρ := hR.abs
  let g : DirectNoise X Ω n → ℝ := (2:ℝ) • (fun ζ => |A ζ|) + K • (fun ζ => |R ζ|)
  have hg : MemLp g p ρ := (hgA.const_smul (2:ℝ)).add (hgR.const_smul K)
  have hv : Measurable V := q.measurable_direct π S.rank S.draw hL (hm n)
  have hle (ζ : DirectNoise X Ω n) : ‖V ζ‖ ≤ g ζ :=
    (Real.norm_eq_abs _).le.trans (hmaj n (J n ζ) ζ)
  have h1 : (1:ENNReal) ≤ (p:ENNReal) := by exact_mod_cast hp
  refine ⟨hg.mono' hv.aestronglyMeasurable (ae_of_all _ hle),?_⟩
  change lpNorm V p ρ ≤ 2 * CA + K * CL
  calc lpNorm V p ρ ≤ lpNorm g p ρ := lpNorm_mono_real hg hle
    _ ≤ lpNorm ((2:ℝ) • (fun ζ => |A ζ|)) p ρ + lpNorm (K • (fun ζ => |R ζ|)) p ρ :=
        lpNorm_add_le (hgA.const_smul (2:ℝ)) h1
    _ = 2 * lpNorm A p ρ + K * lpNorm R p ρ := by
        rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,
          Real.norm_of_nonneg zero_le_two,Real.norm_of_nonneg hK,
          lpNorm_fun_abs hA.aestronglyMeasurable,lpNorm_fun_abs hR.aestronglyMeasurable]
    _ ≤ 2 * CA + K * CL :=
        add_le_add (mul_le_mul_of_nonneg_left (hCA n).2 zero_le_two)
          (mul_le_mul_of_nonneg_left (hCL n).2 hK)

end ParticleReview.Growing
