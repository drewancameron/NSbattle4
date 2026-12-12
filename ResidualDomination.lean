module

public import RecordCoordinateMoment

/-! # Uniform domination of the integrated G2T.57 residuals from the physical coordinate estimate -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling
variable {d : ℕ}

/-- The depth-zero discrepancy is a genuine row L² coordinate at each time. -/
theorem memLp_recordComparisonError (M : Model d) (n : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    MemLp (fun ω => recordComparisonError M n ω t f) 2 (runLaw M.toSamplerData n) := by
  obtain ⟨hm,B,hb⟩ := ordered_recordComparisonError_regular M n 0 ht hf hC
  let u : Fin 0 → ℝ := 0
  have hu : u ∈ timeSimplex 0 0 t := by simp [timeSimplex,StrictMono]
  have h := hm.comp ((measurable_const (a := (⟨u,hu⟩ : timeSimplex 0 0 t))).prodMk measurable_id)
  exact .of_bound h.aestronglyMeasurable B (ae_of_all _ (hb u hu))

/-- The first G2T.55 substitution identifies R with the difference of the
depth-zero and depth-one discrepancy integrals. G2T.58 bounds each in L². -/
theorem lpNorm_recordComparisonResidual_of_coordinate (M : Model d) {H K : ℝ}
    (hK : 0 ≤ K) (hcoord : RecordCoordinateBound M H K) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (runLaw M.toSamplerData n) ≤
      (K + Real.sqrt (1+H)*Real.exp (2*H))*C*(1+2*t) := by
  let μ := runLaw M.toSamplerData n
  let E (k : ℕ) := fun ω => comparisonSimplexIntegral M (recordComparisonError M n ω) t f k
  let R := fun ω => recordComparisonResidual M n ω t f
  let B := (K + Real.sqrt (1+H)*Real.exp (2*H))*C
  have he : R = E 0 - E 1 := by
    funext ω
    have h := recordComparisonError_finite_expansion M n ω ht.1 hf hC 1
    simp only [Finset.sum_range_one,comparisonSimplexIntegral_zero] at h
    change R ω = E 0 ω - E 1 ω
    simpa only [E,R,comparisonSimplexIntegral_zero] using eq_sub_of_add_eq h.symm
  have h₀ : MemLp (E 0) 2 μ := by
    simpa only [E,comparisonSimplexIntegral_zero] using memLp_recordComparisonError M n ht hf hC
  have b₀ : lpNorm (E 0) 2 μ ≤ B := by
    simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using
      lpNorm_comparison_remainder_le M hK hcoord ht hf hC n 0
  have b₁ : lpNorm (E 1) 2 μ ≤ B*(2*t) := by
    simpa only [pow_one,Nat.factorial_one,Nat.cast_one,div_one] using
      lpNorm_comparison_remainder_le M hK hcoord ht hf hC n 1
  change lpNorm R 2 μ ≤ _
  rw [he]
  exact (lpNorm_sub_le h₀ (by norm_num)).trans ((add_le_add b₀ b₁).trans_eq (by dsimp only [B]; ring))

/-- Reverse the fractional-event estimate and keep its actual factor before taking
a bound uniform over the physical rows. -/
theorem lpNorm_integratedRecordResidual_le_completed (M : Model d) (n : ℕ) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2 (runLaw M.toSamplerData n) ≤
      lpNorm (fun ω => recordComparisonResidual M n ω t f) 2 (runLaw M.toSamplerData n) +
        2*C/Real.sqrt (population n) := by
  let μ := runLaw M.toSamplerData n
  let R := fun ω => recordComparisonResidual M n ω t f
  let D := fun ω => integratedRecordResidual M H n ω t f
  let B := 2*C/Real.sqrt (population n)
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (hC 0); dsimp [B]; positivity
  have hbd (ω) : |(D-R) ω| ≤ B := (abs_sub_comm (D ω) (R ω)).trans_le
    (abs_recordComparisonResidual_sub_integrated_le M n ω ht hf hC)
  have hnorm : lpNorm (D-R) 2 μ ≤ B := (lpNorm_mono_real (memLp_const B) hbd).trans_eq
    (by simp [Real.norm_eq_abs,abs_of_nonneg hB])
  change lpNorm D 2 μ ≤ lpNorm R 2 μ + B
  calc
    _ = lpNorm (R+(D-R)) 2 μ := by rw [add_sub_cancel]
    _ ≤ lpNorm R 2 μ + lpNorm (D-R) 2 μ := lpNorm_add_le (memLp_recordComparisonResidual M n ht hf hC) (by norm_num)
    _ ≤ _ := add_le_add le_rfl hnorm

/-- Uniform-in-row, uniform-in-time coordinate domination for each bounded
Borel test. This supplies the majorant for fixed-depth dominated convergence. -/
theorem lpNorm_integratedRecordResidual_of_coordinate (M : Model d) {H K : ℝ}
    (hK : 0 ≤ K) (hcoord : RecordCoordinateBound M H K) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2 (runLaw M.toSamplerData n) ≤
      ((K + Real.sqrt (1+H)*Real.exp (2*H))*(1+2*H)+2)*C := by
  have hc := (abs_nonneg _).trans (hC 0)
  have hroot : 1 ≤ Real.sqrt (population n) := by
    apply Real.one_le_sqrt.mpr; unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbound := (lpNorm_integratedRecordResidual_le_completed M n ht hf hC).trans
    (add_le_add (lpNorm_recordComparisonResidual_of_coordinate M hK hcoord n ht hf hC)
      (div_le_self (by positivity) hroot))
  have htime := mul_le_mul_of_nonneg_left (show 1+2*t ≤ 1+2*H by linarith [ht.2])
    (show 0 ≤ (K+Real.sqrt (1+H)*Real.exp (2*H))*C by positivity)
  exact hbound.trans ((add_le_add htime (le_refl (2*C))).trans_eq (by ring))

/-- The ordered tests have a common actual-row L² bound for all ordered tuples
at each fixed depth. Measurability holds even for bounded Borel leaves. -/
theorem lpNorm_integratedRecordResidual_ordered_of_coordinate (M : Model d) {H K : ℝ}
    (hK : 0 ≤ K) (hcoord : RecordCoordinateBound M H K) (n k : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {u : Fin (k+1) → ℝ} (hu : u ∈ timeSimplex (k+1) 0 t) :
    lpNorm (fun ω => integratedRecordResidual M H n ω (u 0) (orderedResponse M u f)) 2
      (runLaw M.toSamplerData n) ≤ ((K+Real.sqrt (1+H)*Real.exp (2*H))*(1+2*H)+2)*(2^(k+1)*C) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  have h := measurable_orderedResponse_of_angular M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g)
    (u := fun _ : Unit => u) (fun _ => measurable_const) (fun _ i => (hu.2 i).1) hf hC
  exact lpNorm_integratedRecordResidual_of_coordinate M hK hcoord n ⟨(hu.2 0).1.le,(hu.2 0).2.le.trans ht.2⟩
    (h.comp ((measurable_const (a := ())).prodMk measurable_id))
    (abs_orderedResponse_le_of_surface_unit M (surface_unit_of_model M) le_rfl hu hC)

/-- G4.60–63 at the fixed terminal pair and at each ordered deterministic tuple
suffice for G2T.57. G3.42 supplies all per-depth L² dominators on the physical rows. -/
theorem recordResidualLimits_of_integrated_pointwise (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hfixed : Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hdiag : ∀ (k : ℕ) (u : Fin (k+1) → ℝ), u ∈ timeSimplex (k+1) 0 t →
      Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω (u 0)
        (orderedResponse M u f)) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    RecordResidualLimits M t f := by
  apply recordResidualLimits_of_integrated M ht hf hC hfixed hdiag
  intro k
  have hH := ht.1.trans ht.2
  exact ⟨_,fun n _ hu => lpNorm_integratedRecordResidual_ordered_of_coordinate M
    (wordRecordMomentBound_nonneg M hH) (recordCoordinateBound_of_model M hH) n k ht hf hC hu⟩

/-- G2T.59 for the actual record follows from just the two families of fixed
integrated-residual limits, including the completed-event interpolation correction. -/
theorem recordComparisonError_tendsto_of_integrated_pointwise (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hfixed : Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hdiag : ∀ (k : ℕ) (u : Fin (k+1) → ℝ), u ∈ timeSimplex (k+1) 0 t →
      Tendsto (fun n => lpNorm (fun ω => integratedRecordResidual M H n ω (u 0)
        (orderedResponse M u f)) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t f) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  recordComparisonError_tendsto_of_residuals M (wordRecordMomentBound_nonneg M (ht.1.trans ht.2))
    (recordCoordinateBound_of_model M (ht.1.trans ht.2)) ht hf hC
    (recordResidualLimits_of_integrated_pointwise M ht hf hC hfixed hdiag)

end NestedSampling
