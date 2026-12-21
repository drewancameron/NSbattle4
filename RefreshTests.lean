module

public import RefreshBackwardGaussian

/-! # Admissible record words for ordered refreshment products (G4.7) -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d m l : ℕ}

/-- Each inflow uses the same strict cut in the outer indicator and every move. -/
def refreshWordTest (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (f : Point d → ℝ) : List WordOp → Point d → ℝ
  | [] => f
  | .cut a :: w => cutTest M a (refreshWordTest M Rs f w)
  | .inflow a :: w => cutTest M a (refreshProduct M Rs a (refreshWordTest M Rs f w))

structure RefreshTests (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (m l : ℕ) where
  base : Fin l → Point d → ℝ
  continuous_base : ∀ i, Continuous (base i)
  bounded_base : ∀ i, ∃ C : ℝ, ∀ x, |base i x| ≤ C
  oneIndex : Fin l
  likelihoodIndex : Fin l
  one_eq : base oneIndex = fun _ => 1
  likelihood_eq : base likelihoodIndex = M.likelihood
  record : Fin m → Point d → ℝ
  record_span : ∀ i, record i ∈ Submodule.span ℝ
    {g | ∃ j w, g = refreshWordTest M Rs (base j) w}

theorem refreshWordTest_measurable_bound (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) :
    Measurable (refreshWordTest M Rs f w) ∧ ∀ x, |refreshWordTest M Rs f w x| ≤ B := by
  have hc (a : ℝ) {g : Point d → ℝ} (hm : Measurable g) (h : ∀ x, |g x| ≤ B) :
      Measurable (cutTest M a g) ∧ ∀ x, |cutTest M a g x| ≤ B := by
    refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hm measurable_const,
      fun x => ?_⟩
    unfold cutTest
    split
    · exact h x
    · simpa using (abs_nonneg _).trans (h x)
  induction w with
  | nil => exact ⟨hf,hb⟩
  | cons op w ih =>
    cases op with
    | cut a => exact hc a ih.1 ih.2
    | inflow a =>
      exact hc a (measurable_refreshProduct M Rs hRs a ih.1)
        (abs_refreshProduct_le M Rs hRs a ih.2)

theorem refreshWordSpan_measurable_bound (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {F : Fin l → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    {g : Point d → ℝ} (hg : g ∈ Submodule.span ℝ {h | ∃ j w, h = refreshWordTest M Rs (F j) w}) :
    Measurable g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C := by
  refine Submodule.span_induction (p := fun f _ => Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i,w,rfl⟩
    obtain ⟨C,b⟩ := bF i
    obtain ⟨hm,hb⟩ := refreshWordTest_measurable_bound M Rs hRs (hF i) b w
    exact ⟨hm,C,hb⟩
  · exact ⟨measurable_const,0,fun _ => by simp⟩
  · rintro f g _ _ ⟨hf,B,b⟩ ⟨hg,C,c⟩
    exact ⟨hf.add hg,B+C,fun x => (abs_add_le ..).trans (add_le_add (b x) (c x))⟩
  · rintro a f _ ⟨hf,B,b⟩
    exact ⟨hf.const_mul _,|a| * B,fun x =>
      (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (b x) (abs_nonneg _))⟩

theorem RefreshTests.record_measurable_bound {M : Model d}
    {Rs : List (Kernel (Point d) (Point d))} (F : RefreshTests M Rs m l)
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (i : Fin m) :
    Measurable (F.record i) ∧ ∃ C : ℝ, ∀ x, |F.record i x| ≤ C :=
  refreshWordSpan_measurable_bound M Rs hRs (fun j => (F.continuous_base j).measurable)
    F.bounded_base (F.record_span i)

theorem gaussianRefreshList_markov (M : Model d) :
    ∀ R ∈ List.replicate M.T (metropolisKernel M.toSamplerData 0), IsMarkovKernel R := by
  intro R hR
  rw [(List.mem_replicate.mp hR).2]
  infer_instance

/-- Equality of physical words everywhere, including tied seeds. -/
theorem refreshWordTest_gaussian_eq_wordTest (M : Model d) (f : Point d → ℝ)
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) :
    refreshWordTest M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) f w =
      wordTest M f w := by
  induction w with
  | nil => rfl
  | cons op w ih =>
    cases op with
    | cut a => rw [refreshWordTest, wordTest, ih]
    | inflow a =>
      obtain ⟨hm,hb'⟩ := refreshWordTest_measurable_bound M _ (gaussianRefreshList_markov M) hf hb w
      rw [refreshWordTest, wordTest, refreshProduct_gaussian_eq_replacementTest M _ _ hm hb', ih]

theorem refreshWordSpan_gaussian_eq (M : Model d) {F : Fin l → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (bF : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    Submodule.span ℝ {g | ∃ i w, g = refreshWordTest M
      (List.replicate M.T (metropolisKernel M.toSamplerData 0)) (F i) w} =
      Submodule.span ℝ {g | ∃ i w, g = wordTest M (F i) w} := by
  have h i w := refreshWordTest_gaussian_eq_wordTest M _ (hF i) (bF i).choose_spec w
  simp only [h]

def Tests.toRefresh {M : Model d} (F : Tests M m l) :
    RefreshTests M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) m l where
  base := F.base
  continuous_base := F.continuous_base
  bounded_base := F.bounded_base
  oneIndex := F.oneIndex
  likelihoodIndex := F.likelihoodIndex
  one_eq := F.one_eq
  likelihood_eq := F.likelihood_eq
  record := F.record
  record_span i := by
    rw [refreshWordSpan_gaussian_eq M (fun j => (F.continuous_base j).measurable) F.bounded_base]
    exact F.record_span i

def RefreshTests.toTests {M : Model d}
    (F : RefreshTests M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) m l) :
    Tests M m l where
  base := F.base
  continuous_base := F.continuous_base
  bounded_base := F.bounded_base
  oneIndex := F.oneIndex
  likelihoodIndex := F.likelihoodIndex
  one_eq := F.one_eq
  likelihood_eq := F.likelihood_eq
  record := F.record
  record_span i := by
    rw [← refreshWordSpan_gaussian_eq M (fun j => (F.continuous_base j).measurable) F.bounded_base]
    exact F.record_span i

@[simp] theorem Tests.toRefresh_toTests {M : Model d} (F : Tests M m l) :
    F.toRefresh.toTests = F := rfl

@[simp] theorem RefreshTests.toTests_toRefresh {M : Model d}
    (F : RefreshTests M (List.replicate M.T (metropolisKernel M.toSamplerData 0)) m l) :
    F.toTests.toRefresh = F := rfl

end NestedSampling
