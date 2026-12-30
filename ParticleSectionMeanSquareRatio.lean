module

public import ParticleSectionMeanSquareRare
public import ParticleSectionMeanSquareValue
public import ParticleSectionMeanSquareIndex

/-! # Mean-square comparison with the effective mark

A positive prior mean controls the inverse empirical denominator on the
good event. The bounded history statistic controls the complementary
event, including streams where the posterior uses its zero fallback.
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
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

private theorem relative_error {d t δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (h1 : δ ≤ 1)
    (ht : |t - d| < δ * d / 2) :
    0 < t ∧ |d / t - 1| ≤ δ := by
  have hlo : d / 2 ≤ t := by
    linarith [(abs_lt.mp ht).1,mul_le_of_le_one_left hd.le h1]
  have hp := (half_pos hd).trans_le hlo
  refine ⟨hp,?_⟩
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_sub_comm]
  exact ht.le.trans ((mul_div_assoc δ d 2).le.trans (mul_le_mul_of_nonneg_left hlo hδ.le))

omit [MeasurableSpace Ω] in
private theorem effective_good (hL : Measurable L) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hp : 0 < ∫ x, L x ∂π) (q : SectionCoordinate X)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) {n : ℕ} (j : ℕ) (ζ : DirectNoise X Ω n)
    (ht : |History.total z L n j (directHistory z F n ζ) - ∫ x, L x ∂π| <
      δ * (∫ x, L x ∂π) / 2) :
    |q.value π z L j (directHistory z F n ζ) - sectionReport π z F (q.effective π L) j ζ| ≤
      δ * |sectionReport π z F (q.effective π L) j ζ| := by
  cases q with
  | total f hf bf =>
    rw [show (SectionCoordinate.total f hf bf).value π z L j (directHistory z F n ζ) =
      sectionReport π z F ((SectionCoordinate.total f hf bf).effective π L) j ζ from rfl,
      sub_self,abs_zero]
    exact mul_nonneg hδ.le (abs_nonneg _)
  | posterior u hu bu =>
    obtain ⟨hpos,hc⟩ := relative_error hp hδ h1 ht
    let A := sectionReport π z F (fun x => (∫ y, L y ∂π)⁻¹ * sectionContrast π L u x) j ζ
    let t := History.total z L n j (directHistory z F n ζ)
    have he : sectionPosteriorReport π z F L u j ζ = (∫ x, L x ∂π) / t * A := by
      unfold A t
      rw [sectionReport_const_mul]
      simp only [sectionPosteriorReport,History.posterior,ite_eq_right hpos.ne',sectionReport,
        sectionContrast_integral hL bL hu bu hp,sub_zero,total_sectionContrast]
      field_simp
    change |sectionPosteriorReport π z F L u j ζ - A| ≤ δ * |A|
    rw [he,← sub_one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- A bounded second moment for the effective total suffices to approximate
the reported coordinate on the same direct row in mean square. -/
theorem SectionRun.effective_L2 (S : SectionRun π μ ν D Q z F)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C)
    (hp : 0 < ∫ x, L x ∂π) (q : SectionCoordinate X)
    {J : ∀ n, DirectNoise X Ω n → ℕ} (hm : ∀ n, Measurable (J n))
    (hJ : SectionFast π μ H J)
    (hbound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (∫ ζ, (sectionReport π z F (q.effective π L) (J n ζ) ζ)^2 ∂directLaw π μ n) ≤ C) :
    Tendsto (fun n => ∫ ζ, (q.value π z L (J n ζ) (directHistory z F n ζ) -
      sectionReport π z F (q.effective π L) (J n ζ) ζ)^2 ∂directLaw π μ n) atTop (𝓝 0) := by
  obtain ⟨A,hA,ha⟩ := hbound
  obtain ⟨C,hC⟩ := q.statistic_bound z h0
  obtain ⟨B,hB⟩ := q.bounded_effective π bL
  let T (n : ℕ) (ζ : DirectNoise X Ω n) := History.total z L n (J n ζ) (directHistory z F n ζ)
  let R (n : ℕ) (ζ : DirectNoise X Ω n) := sectionReport π z F (q.effective π L) (J n ζ) ζ
  have hr (n : ℕ) : Measurable (R n) :=
    ((measurable_row_total S.rank S.draw (q.measurable_effective π hL) (hm n)).sub_const _).const_mul _
  have hb (n : ℕ) (ζ : DirectNoise X Ω n) : |R n ζ| ≤ (B+B) * Real.sqrt (population n) := by
    unfold R sectionReport
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub ..).trans (add_le_add (Slice.total_bound hB z _ _) (abs_expect_le π hB)))
      (Real.sqrt_nonneg _)
  refine square_rare (A := A) (C := C + |q.centre π L| + (B+B))
    (fun n => (q.measurable_direct π S.rank S.draw hL (hm n)).sub (hr n)) ?_ ?_
  · intro n ζ
    rw [add_mul]
    refine (abs_sub ..).trans (add_le_add ?_ (hb n ζ))
    rw [q.value_eq,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub ..).trans (add_le_add (hC n _ _) le_rfl)) (Real.sqrt_nonneg _)
  intro δ hδ h1
  let d := ∫ x, L x ∂π
  refine ⟨fun n => {ζ | δ * d / 2 ≤ |T n ζ - d|},fun n =>
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_row_total S.rank S.draw hL (hm n)).sub_const d)),
    S.denominator_fast hL bL hJ _ (half_pos (mul_pos hδ hp)),?_⟩
  filter_upwards [ha] with n hn
  have hmR : MemLp (R n) 2 (directLaw π μ n) :=
    .of_bound (hr n).aestronglyMeasurable _ (ae_of_all _ (hb n))
  refine ⟨fun ζ => δ * |R n ζ|,hmR.abs.const_mul _,?_,fun ζ hζ =>
    effective_good hL bL hp q hδ h1 (J n ζ) ζ (not_le.mp hζ)⟩
  simp only [mul_pow,sq_abs,integral_const_mul]
  rw [mul_comm A]
  refine (mul_le_mul_of_nonneg_left hn (sq_nonneg δ)).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le h1) hA.le

end ParticleReview.Growing
