module

public import RefreshOperator
public import RefreshRegularity

/-! # A common envelope for ordered strict refreshment moves

For G3.8–10 the cutoff can be chosen from the entire history. Domination
therefore holds at every physical seed. Prior invariance enters only in
integrating the envelope, independently of the order of the moves. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- The positive operator I + R, independent of the cutoff. -/
def refreshStepEnvelope (R : Kernel (Point d) (Point d)) (f : Point d → ℝ) (x : Point d) : ℝ :=
  f x + ∫ y, f y ∂R x

/-- The positive factors are ordered just as in the physical product. -/
def refreshEnvelope (Rs : List (Kernel (Point d) (Point d))) (f : Point d → ℝ) : Point d → ℝ :=
  Rs.foldr refreshStepEnvelope f

private theorem abs_kernelMean_le (R : Kernel (Point d) (Point d)) [IsMarkovKernel R]
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    |∫ y, f y ∂R x| ≤ B := by
  simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := R x) (f := f)
    (ae_of_all _ hb)

theorem refreshEnvelope_properties (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) {f : Point d → ℝ} (hf : Measurable f)
    (hn : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (refreshEnvelope Rs f) ∧ 0 ≤ refreshEnvelope Rs f ∧
      ∀ x, |refreshEnvelope Rs f x| ≤ 2 ^ Rs.length * B := by
  induction Rs with
  | nil => simpa [refreshEnvelope] using And.intro hf (And.intro hn hb)
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hm,hp,hb'⟩ := ih hRs
    refine ⟨hm.add (hm.stronglyMeasurable.integral_kernel (κ := R)).measurable,
      fun x => add_nonneg (hp x) (integral_nonneg hp), ?_⟩
    intro x
    change |refreshEnvelope Rs f x + ∫ y, refreshEnvelope Rs f y ∂R x| ≤ _
    apply (abs_add_le ..).trans
    simpa only [List.length_cons, pow_succ', mul_assoc, two_mul, add_mul] using
      add_le_add (hb' x) (abs_kernelMean_le R hb' x)

theorem refreshStep_nonneg (M : Model d) (R : Kernel (Point d) (Point d)) (a : ℝ)
    {f : Point d → ℝ} (hn : 0 ≤ f) : 0 ≤ refreshStep M R a f := by
  intro x
  apply integral_nonneg
  intro y
  dsimp only [Pi.zero_apply]; split <;> exact hn _

/-- A positive majorant can be propagated through either acceptance or rejection. -/
theorem refreshStep_le_envelope (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (a : ℝ) {f g : Point d → ℝ} (hn : 0 ≤ f) (hfg : f ≤ g)
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    refreshStep M R a f ≤ refreshStepEnvelope R g := by
  intro x
  have hi : Integrable g (R x) := .of_bound hg.aestronglyMeasurable _ (ae_of_all _ hb)
  calc
    _ ≤ ∫ y, (g x + g y) ∂R x := by
      unfold refreshStep
      refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_)
        ((integrable_const _).add hi) (ae_of_all _ fun y => ?_)
      · dsimp only [Pi.zero_apply]; split <;> exact hn _
      · change (if M.mass y < a then f y else f x) ≤ g x + g y
        split
        · exact (hfg y).trans (le_add_of_nonneg_left ((hn x).trans (hfg x)))
        · exact (hfg x).trans (le_add_of_nonneg_right ((hn y).trans (hfg y)))
    _ = _ := by rw [integral_add (integrable_const _) hi]; simp [refreshStepEnvelope]

/-- All cutoffs share a single envelope, including at a seed on the shell. -/
theorem refreshProduct_le_envelope (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (a : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (hn : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    0 ≤ refreshProduct M Rs a f ∧ refreshProduct M Rs a f ≤ refreshEnvelope Rs f := by
  induction Rs with
  | nil => exact ⟨hn,le_rfl⟩
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hp,hle⟩ := ih hRs
    obtain ⟨hm,_,hb'⟩ := refreshEnvelope_properties Rs hRs hf hn hb
    exact ⟨refreshStep_nonneg M R a hp, refreshStep_le_envelope M R a hp hle hm hb'⟩

/-- Integrating a Markov factor preserves the prior mean under invariance. -/
theorem integral_refreshKernel (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] (hR : R.Invariant M.prior) {f : Point d → ℝ} (hi : Integrable f M.prior) :
    (∫ x, ∫ y, f y ∂R x ∂M.prior) = ∫ y, f y ∂M.prior := by
  have hc : Integrable f ((R ∘ₖ Kernel.const (Point d) M.prior) 0) := by
    rw [hR.comp_const, Kernel.const_apply]
    exact hi
  have he := Kernel.integral_comp hc
  rw [hR.comp_const, Kernel.const_apply] at he
  exact he.symm

/-- Each invariant factor contributes exactly a factor two to the prior mean. -/
theorem integral_refreshEnvelope (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hπ : ∀ R ∈ Rs, R.Invariant M.prior)
    {f : Point d → ℝ} (hf : Measurable f) (hn : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, refreshEnvelope Rs f x ∂M.prior) = 2 ^ Rs.length * ∫ x, f x ∂M.prior := by
  induction Rs with
  | nil => simp [refreshEnvelope]
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hπR,hπ⟩ := List.forall_mem_cons.mp hπ
    obtain ⟨hm,_,hb'⟩ := refreshEnvelope_properties Rs hRs hf hn hb
    have hi : Integrable (refreshEnvelope Rs f) M.prior :=
      .of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb')
    have hj : Integrable (fun x => ∫ y, refreshEnvelope Rs f y ∂R x) M.prior :=
      .of_bound hm.stronglyMeasurable.integral_kernel.aestronglyMeasurable _
        (ae_of_all _ (abs_kernelMean_le R hb'))
    change (∫ x, refreshEnvelope Rs f x + (∫ y, refreshEnvelope Rs f y ∂R x) ∂M.prior) = _
    rw [integral_add hi hj, integral_refreshKernel M R hπR hi, ih hRs hπ,
      List.length_cons,pow_succ',mul_assoc,two_mul]

/-- A strict cut changes its decision only in the half-open strip. The upper
endpoint is excluded even for kernels with atoms there. -/
theorem abs_refreshStep_sub_le_strip (M : Model d) (R : Kernel (Point d) (Point d))
    [IsMarkovKernel R] {l u a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x : Point d) :
    |refreshStep M R a f x - refreshStep M R b f x| ≤
      2 * B * (R x).real (M.mass ⁻¹' Ico l u) := by
  let S := M.mass ⁻¹' Ico l u
  have hs : MeasurableSet S := M.measurable_mass measurableSet_Ico
  have hi (t : ℝ) : Integrable (fun y => if M.mass y < t then f y else f x) (R x) := by
    refine .of_bound (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
      hf measurable_const).aestronglyMeasurable B (ae_of_all _ fun y => ?_)
    split <;> exact hB _
  have hg : Integrable (S.indicator (1 : Point d → ℝ)) (R x) :=
    (integrable_const _).indicator hs
  rw [refreshStep,refreshStep,← integral_sub (hi a) (hi b),← Real.norm_eq_abs,
    ← integral_indicator_one hs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  by_cases h : y ∈ S
  · rw [indicator_of_mem h, Pi.one_apply, mul_one, two_mul]
    apply (abs_sub ..).trans
    apply add_le_add <;> split <;> exact hB _
  · rw [indicator_of_notMem h,mul_zero]
    change M.mass y ∉ Ico l u at h
    by_cases hy : M.mass y < l
    · simp [hy.trans_le ha.1,hy.trans_le hb.1]
    · have hu : u ≤ M.mass y := le_of_not_gt fun h' => h ⟨le_of_not_gt hy,h'⟩
      simp [not_lt.mpr (ha.2.trans hu),not_lt.mpr (hb.2.trans hu)]

end NestedSampling
