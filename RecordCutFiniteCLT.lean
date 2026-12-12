module

public import LocalPhysicalDriftLimit

/-! # Finite-dimensional convergence for the actual record and moving-cut coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ}

/-- G4.65 on every deterministic terminal pair in the physical word span,
with square integrability of each finite-row comparison error. -/
theorem recordComparisonError_L2_of_mem_physicalWordSpan (M : Model d) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {g : Point d → ℝ} (hg : g ∈ physicalWordSpan M F) :
    (∀ n, MemLp (fun ω => recordComparisonError M n ω t g) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (fun ω => recordComparisonError M n ω t g) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  obtain ⟨hm,B,hb⟩ := physicalWordSpan_measurable_bound M (fun i => (hF i).measurable) bF hg
  exact ⟨fun n => memLp_recordComparisonError M n ht hm hb,
    recordComparisonError_tendsto_of_residualLimits M ht hm hb
      (recordResidualLimits_of_mem_physicalWordSpan M ht hF bF i₁ h₁ hg)⟩

/-- Deterministic terminal times can select different physical span members.
The Gaussian covariance includes every pair of times and tests. -/
theorem centeredRecord_vector_clt_of_mem_physicalWordSpan (M : Model d)
    {F : Fin l → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) (i₁ : Fin l) (h₁ : F i₁ = fun _ => 1)
    {H : ℝ} (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H)
    (g : Fin p → Point d → ℝ) (hg : ∀ i, g i ∈ physicalWordSpan M F) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => centeredRecord M n ω (t i) (g i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (xiCovMatrix M t g)) := by
  have h i := physicalWordSpan_measurable_bound M (fun j => (hF j).measurable) bF (hg i)
  exact centeredRecord_vector_clt_of_residualLimits M hH t g (fun i => (h i).1) (fun i => (h i).2)
    (fun i => recordResidualLimits_of_mem_physicalWordSpan M (t i).2 hF bF i₁ h₁ (hg i))

def recordCutCoord : Fin m ⊕ Fin l → Coord m l
  | .inl i => .record i
  | .inr i => .cut i

def recordCutTest (M : Model d) (F : Tests M m l) (t : ℝ) : Fin m ⊕ Fin l → Point d → ℝ
  | .inl i => F.record i
  | .inr i => cutTest M (r t) (F.base i)

theorem recordCutTest_mem_physicalWordSpan (M : Model d) (F : Tests M m l) {t : ℝ}
    (ht : 0 ≤ t) (i : Fin m ⊕ Fin l) :
    recordCutTest M F t i ∈ physicalWordSpan M F.base := by
  cases i with
  | inl j => exact F.record_span j
  | inr j =>
    let a : Icc (0:ℝ) 1 := ⟨r t, (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
    exact Submodule.subset_span ⟨j,[WordOp.cut a],rfl⟩

/-- The strict cut applies to the interpolated record. Its deterministic
record center equals the specified live center, even at time zero. -/
theorem fluctuation_recordCut_eq_centeredRecord (M : Model d) (F : Tests M m l)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin m ⊕ Fin l) :
    fluctuation M F n ω t (recordCutCoord i) = centeredRecord M n ω t (recordCutTest M F t i) := by
  cases i with
  | inl j => rfl
  | inr j => simp only [recordCutCoord,recordCutTest,fluctuation,observation,centre,
      centeredRecord,fluidRecordMean_cutTest]

theorem limitCov_recordCut (M : Model d) (F : Tests M m l) (s : ℝ) (i : Fin m ⊕ Fin l)
    (t : ℝ) (j : Fin m ⊕ Fin l) :
    limitCov M F s (recordCutCoord i) t (recordCutCoord j) =
      xiCov M s (recordCutTest M F s i) t (recordCutTest M F t j) := by
  cases i <;> cases j <;> rfl

/-- Joint convergence of any finite list of record and moving-cut fluctuations
on the closed clock interval. Repeated coordinates, repeated times and singular
covariances are permitted. -/
theorem fluctuation_recordCut_vector_clt_of_model (M : Model d) (F : Tests M m l)
    {H : ℝ} (hH : 0 ≤ H) {p : ℕ} (t : Fin p → ClockInterval H) (i : Fin p → Fin m ⊕ Fin l) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j =>
      fluctuation M F n ω (t j) (recordCutCoord (i j)))) atTop id (runLaw M.toSamplerData)
      (multivariateGaussian 0 (Matrix.of fun a b : Fin p => limitCov M F (t a) (recordCutCoord (i a))
        (t b) (recordCutCoord (i b)))) := by
  simp only [fluctuation_recordCut_eq_centeredRecord,limitCov_recordCut]
  exact centeredRecord_vector_clt_of_mem_physicalWordSpan M F.continuous_base F.bounded_base
    F.oneIndex F.one_eq hH t (fun j => recordCutTest M F (t j) (i j))
    (fun j => recordCutTest_mem_physicalWordSpan M F (t j).2.1 (i j))

end NestedSampling
