module

public import KernelContinuity
import FluidUniqueness

/-! # Countable determining words for the strict mass cuts (G3.20) -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace NestedSampling

/-- Rational masses for both kinds of strict-cut word letter. -/
abbrev RationalWordOp := Icc (0 : ℚ) 1 ⊕ Icc (0 : ℚ) 1

def castWordMass (q : Icc (0 : ℚ) 1) : Icc (0 : ℝ) 1 :=
  ⟨q.val, by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩

/-- Decode both letter kinds using the same real parameter map. -/
def decodeWordOp {α : Type*} (v : α → Icc (0 : ℝ) 1) : α ⊕ α → WordOp
  | .inl q => .cut (v q)
  | .inr q => .inflow (v q)

/-- Encode every occurrence of the same mass by the same value. -/
def encodeWord {α : Type*} (v : Icc (0 : ℝ) 1 → α) (w : List WordOp) : List (α ⊕ α) :=
  w.map fun op => match op with
    | .cut a => .inl (v a)
    | .inflow a => .inr (v a)

/-- The left summand is a cut. The right summand uses its single mass for
both the cut and the replacement kernel. -/
def RationalWordOp.toWordOp : RationalWordOp → WordOp := decodeWordOp castWordMass

theorem exists_rational_mass_approx (a : Icc (0 : ℝ) 1) :
    ∃ q : ℕ → Icc (0 : ℚ) 1, Monotone q ∧ (∀ j, ((q j).val : ℝ) ≤ a) ∧
      Tendsto (fun j => ((q j).val : ℝ)) atTop (𝓝 a.val) := by
  obtain ⟨u, hm, hu, ht⟩ := Real.exists_seq_rat_strictMono_tendsto a
  let q (j : ℕ) : Icc (0 : ℚ) 1 := ⟨max 0 (u j), le_max_left _ _, max_le zero_le_one (by
    exact_mod_cast (hu j).le.trans a.2.2)⟩
  refine ⟨q, fun i j hij => max_le_max le_rfl (hm.monotone hij), ?_, ?_⟩
  · intro j
    change (↑(max 0 (u j)) : ℝ) ≤ a
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le a.2.1 (hu j).le
  · change Tendsto (fun j => ((max 0 (u j) : ℚ) : ℝ)) _ _
    simpa only [Rat.cast_max,Rat.cast_zero,max_eq_right a.2.1] using
      (tendsto_const_nhds (x := (0:ℝ))).max ht

/-- The same chosen sequence is used wherever the same mass occurs in a word.
At mass zero it is identically zero. -/
def rationalWordMass (a : Icc (0 : ℝ) 1) : ℕ → Icc (0 : ℚ) 1 :=
  (exists_rational_mass_approx a).choose

theorem rationalWordMass_from_below (a : Icc (0 : ℝ) 1) :
    Monotone (rationalWordMass a) ∧ (∀ j, ((rationalWordMass a j).val : ℝ) ≤ a) ∧
    Tendsto (fun j => ((rationalWordMass a j).val : ℝ)) atTop (𝓝 a.val) :=
  (exists_rational_mass_approx a).choose_spec

theorem rationalWordMass_zero (j : ℕ) :
    (rationalWordMass ⟨0,by simp⟩ j).val = 0 := by
  have h := (rationalWordMass_from_below ⟨0,by simp⟩).2.1 j
  have hq := (rationalWordMass ⟨0,by simp⟩ j).property.1
  change ((rationalWordMass ⟨0,by simp⟩ j).val : ℝ) ≤ 0 at h
  exact le_antisymm (by exact_mod_cast h) hq

/-- Replacing the parameters preserves the word length and both letter types. -/
def rationalWordApprox (j : ℕ) (w : List WordOp) : List RationalWordOp :=
  encodeWord (fun a => rationalWordMass a j) w

variable {d : ℕ}

/-- The countable collection containing each rational approximant on a fixed leaf. -/
theorem countable_rational_wordTests (M : Model d) (f : Point d → ℝ) :
    (range (fun w : List RationalWordOp => wordTest M f (w.map RationalWordOp.toWordOp))).Countable :=
  countable_range _

/-- Strict-cut words preserve the common pointwise envelope of their Borel leaf. -/
theorem wordTest_measurable_bound (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) :
    Measurable (wordTest M f w) ∧ ∀ x, |wordTest M f w x| ≤ B := by
  have hcut (a : ℝ) {g : Point d → ℝ} (hm : Measurable g) (h : ∀ x, |g x| ≤ B) :
      Measurable (cutTest M a g) ∧ ∀ x, |cutTest M a g x| ≤ B := by
    refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hm measurable_const, fun x => ?_⟩
    unfold cutTest
    split_ifs
    · exact h x
    · simpa using (abs_nonneg _).trans (h x)
  induction w with
  | nil => exact ⟨hf,hb⟩
  | cons op w ih =>
    cases op with
    | cut a => exact hcut a ih.1 ih.2
    | inflow a =>
      exact hcut a (measurable_iterate_attemptTest M a M.T ih.1)
        (abs_iterate_attemptTest_le M a M.T ih.2)

private theorem tendsto_cutTest_from_below (M : Model d) {a : ℕ → ℝ} {v : ℝ}
    (ha : ∀ j, a j ≤ v) (ht : Tendsto a atTop (𝓝 v))
    {g : ℕ → Point d → ℝ} {f : Point d → ℝ} (x : Point d)
    (hg : Tendsto (fun j => g j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => cutTest M (a j) (g j) x) atTop (𝓝 (cutTest M v f x)) := by
  by_cases h : M.mass x < v
  · simp only [cutTest, h, ↓reduceIte]
    apply hg.congr'
    filter_upwards [ht.eventually_const_lt h] with j hj
    simp [hj]
  · simp only [cutTest, h, ↓reduceIte]
    apply tendsto_nhds_of_eventually_eq
    exact Filter.Eventually.of_forall fun j => by simp [not_lt.mpr ((ha j).trans (le_of_not_gt h))]

private theorem tendsto_wordTest_decode (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {α : Type*} (v : α → Icc (0 : ℝ) 1)
    (q : Icc (0 : ℝ) 1 → ℕ → α) (hle : ∀ a j, (v (q a j)).val ≤ a)
    (ht : ∀ a, Tendsto (fun j => (v (q a j)).val) atTop (𝓝 a.val)) (w : List WordOp) (x : Point d) :
    Tendsto (fun j => wordTest M f ((encodeWord (fun a => q a j) w).map (decodeWordOp v)) x)
      atTop (𝓝 (wordTest M f w x)) := by
  induction w generalizing x with
  | nil => exact tendsto_const_nhds
  | cons op w ih =>
    have hw j := wordTest_measurable_bound M hf hb ((encodeWord (fun a => q a j) w).map (decodeWordOp v))
    cases op with
    | cut a => exact tendsto_cutTest_from_below M (hle a) (ht a) x (ih x)
    | inflow a =>
      apply tendsto_cutTest_from_below M (hle a) (ht a)
      exact tendsto_replacementTest_pointwise M (ht a) (fun j => (hw j).1) (fun j => (hw j).2) ih x

/-- G3.20 for an entire finite word. The convergence includes every point of
each cutoff shell, for the actual strict values of the test. -/
theorem tendsto_rationalWordApprox (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) (x : Point d) :
    Tendsto (fun j => wordTest M f ((rationalWordApprox j w).map RationalWordOp.toWordOp) x)
      atTop (𝓝 (wordTest M f w x)) :=
  tendsto_wordTest_decode M hf hb castWordMass rationalWordMass
    (fun a => (rationalWordMass_from_below a).2.1) (fun a => (rationalWordMass_from_below a).2.2) w x

/-- Rational-word evaluations converge under every finite measure using the
same approximating sequence, including finitely supported and predictive laws. -/
theorem tendsto_integral_rationalWordApprox (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Tendsto (fun j => ∫ x, wordTest M f ((rationalWordApprox j w).map RationalWordOp.toWordOp) x ∂μ)
      atTop (𝓝 (∫ x, wordTest M f w x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · exact fun j => (wordTest_measurable_bound M hf hb _).1.aestronglyMeasurable
  · exact integrable_const _
  · exact fun j => ae_of_all μ (wordTest_measurable_bound M hf hb _).2
  · exact ae_of_all μ (tendsto_rationalWordApprox M hf hb w)

/-- The same sequence of words gives simultaneous convergence for any family of
finite measures, in particular the finitely many empirical and predictive laws on a row. -/
theorem tendsto_integrals_rationalWordApprox (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) {ι : Type*}
    (μ : ι → Measure (Point d)) [∀ i, IsFiniteMeasure (μ i)] :
    Tendsto (fun j i => ∫ x, wordTest M f ((rationalWordApprox j w).map RationalWordOp.toWordOp) x ∂μ i)
      atTop (𝓝 (fun i => ∫ x, wordTest M f w x ∂μ i)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_integral_rationalWordApprox M hf hb w (μ i)

private theorem uniform_fluid_mean_of_bounded_pointwise (M : Model d) (H : ℝ) {B : ℝ}
    {g : Point d → ℝ} {G : ℕ → Point d → ℝ} (hg : Measurable g ∧ ∀ x, |g x| ≤ B)
    (hG : ∀ j, Measurable (G j) ∧ ∀ x, |G j x| ≤ B)
    (htest : ∀ x, Tendsto (fun j => G j x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn (fun j t => fluidRecordMean M t (G j)) (fun t => fluidRecordMean M t g)
      atTop (Icc 0 H) := by
  let e (j : ℕ) (x : Point d) := |g x - G j x|
  have he (j) : Measurable (e j) := by
    simpa [e, Real.norm_eq_abs] using (hg.1.sub (hG j).1).norm
  have hbE (j x) : e j x ≤ 2*B := (abs_sub _ _).trans (by linarith [(hG j).2 x,hg.2 x])
  have hi (j) : Integrable (e j) M.prior := .of_bound (he j).aestronglyMeasurable _ (ae_of_all _ fun x =>
    (abs_of_nonneg (abs_nonneg _)).le.trans (hbE j x))
  have hlim : Tendsto (fun j => ∫ x, e j x ∂M.prior) atTop (𝓝 0) := by
    have hpt x : Tendsto (fun j => e j x) atTop (𝓝 (0:ℝ)) := by
      simpa only [e, sub_self, abs_zero] using
        ((tendsto_const_nhds (x := g x)).sub (htest x)).abs
    simpa using tendsto_integral_of_dominated_convergence (μ := M.prior) (fun _ => 2*B)
      (fun j => (he j).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ fun x => (abs_of_nonneg (abs_nonneg _)).le.trans (hbE j x)) (ae_of_all _ hpt)
  have hlim' : Tendsto (fun j => Real.exp H*(∫ x, e j x ∂M.prior)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (Real.exp H)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hlim'.eventually_lt_const hε] with j hj
  intro t ht
  let ν := fluidRecordLaw M t
  have hig : Integrable g ν := .of_bound hg.1.aestronglyMeasurable B (ae_of_all _ hg.2)
  have hiG : Integrable (G j) ν := .of_bound (hG j).1.aestronglyMeasurable B (ae_of_all _ (hG j).2)
  change dist (fluidRecordMean M t g) (fluidRecordMean M t (G j)) < ε
  rw [Real.dist_eq, ← integral_fluidRecordLaw, ← integral_fluidRecordLaw, ← integral_sub hig hiG]
  refine lt_of_le_of_lt ?_ hj
  calc
    _ ≤ ∫ x, e j x ∂ν := by
      simpa only [e, Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun x => g x - G j x)
    _ ≤ ∫ x, e j x ∂((Real.exp t).toNNReal • M.prior) :=
      integral_mono_measure ((borelInflow_fluidRecordLaw M H).1.measure_le_exp M ht)
        (ae_of_all _ fun x => abs_nonneg _) (hi j).smul_measure_nnreal
    _ ≤ _ := by
      rw [integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (integral_nonneg fun x => abs_nonneg _)

/-- G3.20's uniform deterministic centering for rational-word approximation.
The measure domination of the fluid record is uniform through the whole horizon. -/
theorem tendstoUniformlyOn_fluidRecordMean_rationalWordApprox (M : Model d)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) (H : ℝ) :
    TendstoUniformlyOn (fun j t => fluidRecordMean M t
      (wordTest M f ((rationalWordApprox j w).map RationalWordOp.toWordOp)))
      (fun t => fluidRecordMean M t (wordTest M f w)) atTop (Icc 0 H) :=
  uniform_fluid_mean_of_bounded_pointwise M H (wordTest_measurable_bound M hf hb _)
    (fun _ => wordTest_measurable_bound M hf hb _) (tendsto_rationalWordApprox M hf hb w)

/-- Rationals together with the specified fixed mass parameters. In particular
zero and one are available, and the alphabet is countable for countably many constants. -/
def wordMassAlphabet (S : Set (Icc (0 : ℝ) 1)) : Set (Icc (0 : ℝ) 1) := S ∪ range castWordMass

theorem countable_wordMassAlphabet {S : Set (Icc (0 : ℝ) 1)} (hS : S.Countable) :
    (wordMassAlphabet S).Countable := hS.union (countable_range _)

/-- Every parameter in the alphabet is held exactly fixed at every depth of the
approximation. All other parameters are rounded from below. -/
def wordMassApproxWithFixed (S : Set (Icc (0 : ℝ) 1)) (a : Icc (0 : ℝ) 1) (j : ℕ) :
    wordMassAlphabet S := by
  classical
  exact if h : a ∈ wordMassAlphabet S then ⟨a,h⟩
    else ⟨castWordMass (rationalWordMass a j), Or.inr (mem_range_self _)⟩

theorem wordMassApproxWithFixed_eq (S : Set (Icc (0 : ℝ) 1)) {a : Icc (0 : ℝ) 1}
    (ha : a ∈ wordMassAlphabet S) (j : ℕ) : (wordMassApproxWithFixed S a j).val = a := by
  simp [wordMassApproxWithFixed,ha]

/-- All occurrences of a parameter use one sequence from below. Specified
fixed constants are held exactly at every index. -/
theorem wordMassApproxWithFixed_from_below (S : Set (Icc (0 : ℝ) 1)) (a : Icc (0 : ℝ) 1) :
    (∀ j, (wordMassApproxWithFixed S a j).val.val ≤ a.val) ∧
    Tendsto (fun j => (wordMassApproxWithFixed S a j).val.val) atTop (𝓝 a.val) := by
  by_cases ha : a ∈ wordMassAlphabet S
  · simp only [wordMassApproxWithFixed_eq S ha, le_refl, implies_true, true_and]
    exact tendsto_const_nhds
  · simpa only [wordMassApproxWithFixed, ha, ↓reduceDIte, castWordMass] using
      (rationalWordMass_from_below a).2

/-- Countable determining class for words with fixed constants adjoined.
A single alphabet point encodes the entire inflow letter, including its kernel. -/
theorem countable_wordTests_withFixed (M : Model d) (f : Point d → ℝ)
    {S : Set (Icc (0 : ℝ) 1)} (hS : S.Countable) :
    (range fun w : List (wordMassAlphabet S ⊕ wordMassAlphabet S) =>
      wordTest M f (w.map (decodeWordOp Subtype.val))).Countable := by
  let : Countable (wordMassAlphabet S) := (countable_wordMassAlphabet hS).to_subtype
  exact countable_range _

theorem tendsto_wordTest_withFixed (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (S : Set (Icc (0 : ℝ) 1)) (w : List WordOp) (x : Point d) :
    Tendsto (fun j => wordTest M f ((encodeWord (fun a => wordMassApproxWithFixed S a j) w).map
      (decodeWordOp Subtype.val)) x) atTop (𝓝 (wordTest M f w x)) := by
  apply tendsto_wordTest_decode M hf hb Subtype.val (wordMassApproxWithFixed S) _ _ w x
  · exact fun a => (wordMassApproxWithFixed_from_below S a).1
  · exact fun a => (wordMassApproxWithFixed_from_below S a).2

/-- The fixed-constant approximants use the same sequence for all finite empirical,
predictive and deterministic measures, even when the original word has repeated parameters. -/
theorem tendsto_integrals_wordTest_withFixed (M : Model d) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (S : Set (Icc (0 : ℝ) 1)) (w : List WordOp)
    {ι : Type*} (μ : ι → Measure (Point d)) [∀ i, IsFiniteMeasure (μ i)] :
    Tendsto (fun j i => ∫ x, wordTest M f ((encodeWord (fun a => wordMassApproxWithFixed S a j) w).map
      (decodeWordOp Subtype.val)) x ∂μ i) atTop (𝓝 (fun i => ∫ x, wordTest M f w x ∂μ i)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun j => (wordTest_measurable_bound M hf hb _).1.aestronglyMeasurable) (integrable_const _)
    (fun j => ae_of_all (μ i) (wordTest_measurable_bound M hf hb _).2)
    (ae_of_all (μ i) (tendsto_wordTest_withFixed M hf hb S w))

/-- The original and the fixed-constant approximate words have uniformly close
deterministic record means on the entire observation horizon. -/
theorem tendstoUniformlyOn_fluidRecordMean_wordTest_withFixed (M : Model d)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (S : Set (Icc (0 : ℝ) 1)) (w : List WordOp) (H : ℝ) :
    TendstoUniformlyOn (fun j t => fluidRecordMean M t (wordTest M f
      ((encodeWord (fun a => wordMassApproxWithFixed S a j) w).map (decodeWordOp Subtype.val))))
      (fun t => fluidRecordMean M t (wordTest M f w)) atTop (Icc 0 H) :=
  uniform_fluid_mean_of_bounded_pointwise M H (wordTest_measurable_bound M hf hb _)
    (fun _ => wordTest_measurable_bound M hf hb _) (tendsto_wordTest_withFixed M hf hb S w)

end NestedSampling
