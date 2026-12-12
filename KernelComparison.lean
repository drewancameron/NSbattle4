module

public import KernelInvariance

/-! # A cutoff-independent upper bound for constrained replacements -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace NestedSampling
variable {d : ℕ}

/-- The positive operator I + K₁ dominates a constrained attempt on nonnegative tests. -/
def attemptEnvelope (M : Model d) (f : Point d → ℝ) (x : Point d) : ℝ :=
  f x + attemptTest M 1 f x

private theorem integrable_attemptPayoff (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : Point d) :
    Integrable (fun e => attemptPayoff M a f (x,e)) M.proposal :=
  Integrable.of_bound ((measurable_attemptPayoff M a hf).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable B (ae_of_all _ fun e =>
      abs_attemptPayoff_le M a hb (x,e))

theorem attemptTest_nonneg (M : Model d) (a : ℝ) {f : Point d → ℝ} (hf : 0 ≤ f) :
    0 ≤ attemptTest M a f := by
  intro x
  rw [attemptTest_eq_integral]
  apply integral_nonneg
  intro e
  have hα := massAcceptance_mem_Icc M a x (x+e)
  exact add_nonneg (mul_nonneg hα.1 (hf _)) (mul_nonneg (sub_nonneg.mpr hα.2) (hf _))

theorem attemptTest_mono (M : Model d) (a : ℝ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {B C : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hC : ∀ x, |g x| ≤ C) (hfg : f ≤ g) : attemptTest M a f ≤ attemptTest M a g := by
  intro x
  rw [attemptTest_eq_integral, attemptTest_eq_integral]
  apply integral_mono (integrable_attemptPayoff M a hf hB x) (integrable_attemptPayoff M a hg hC x)
  intro e
  have hα := massAcceptance_mem_Icc M a x (x+e)
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg _) hα.1)
    (mul_le_mul_of_nonneg_left (hfg _) (sub_nonneg.mpr hα.2))

/-- The upper bound is independent of a for each physical seed, including seeds on the cutoff. -/
theorem attemptTest_le_envelope (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    attemptTest M a f ≤ attemptEnvelope M f := by
  intro x
  change attemptTest M a f x ≤ f x + attemptTest M 1 f x
  simp only [attemptTest_eq_integral]
  have hI := integrable_attemptPayoff M 1 hf hb x
  calc
    _ ≤ ∫ e, (f x + attemptPayoff M 1 f (x,e)) ∂M.proposal := by
      apply integral_mono (integrable_attemptPayoff M a hf hb x) ((integrable_const _).add hI)
      intro e
      have ha := massAcceptance_mem_Icc M a x (x+e)
      have h1 := massAcceptance_mem_Icc M 1 x (x+e)
      have hacc : massAcceptance M a x (x+e) ≤ massAcceptance M 1 x (x+e) := by
        by_cases h : M.mass (x+e) < a
        · simp [massAcceptance, h, M.mass_lt_one]
        · simpa [massAcceptance, h] using h1.1
      dsimp [attemptPayoff]
      nlinarith [mul_nonneg (sub_nonneg.mpr hacc) (hpos (x+e)), mul_nonneg ha.1 (hpos x),
        mul_nonneg (sub_nonneg.mpr h1.2) (hpos x)]
    _ = _ := by rw [integral_add (integrable_const _) hI]; simp

theorem iterate_attemptEnvelope_properties (M : Model d) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable ((attemptEnvelope M)^[k] f) ∧ 0 ≤ (attemptEnvelope M)^[k] f ∧
      ∀ x, |((attemptEnvelope M)^[k] f) x| ≤ 2 ^ k * B := by
  induction k with
  | zero => simpa using And.intro hf (And.intro hpos hb)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hm, hp, hb'⟩ := ih
    refine ⟨hm.add (measurable_attemptTest M 1 hm), fun x => add_nonneg (hp x) (attemptTest_nonneg M 1 hp x), ?_⟩
    intro x
    apply (abs_add_le ..).trans
    have h := add_le_add (hb' x) (abs_attemptTest_le M 1 hb' x)
    simpa [pow_succ, mul_assoc, two_mul, mul_add] using h

/-- Every k-step constrained test is dominated pointwise by the same k-fold envelope.
Consequently the cutoff may depend arbitrarily on the history at the seed. -/
theorem iterate_attemptTest_le_envelope (M : Model d) (a : ℝ) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (attemptTest M a)^[k] f ≤ (attemptEnvelope M)^[k] f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hE, hEpos, hEB⟩ := iterate_attemptEnvelope_properties M k hf hpos hb
    exact (attemptTest_mono M a (measurable_iterate_attemptTest M a k hf) hE
      (abs_iterate_attemptTest_le M a k hb) hEB ih).trans (attemptTest_le_envelope M a hE hEpos hEB)

/-- The prior integral of each power of the envelope is exactly 2^k times the original mean. -/
theorem integral_iterate_attemptEnvelope (M : Model d) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ x, ((attemptEnvelope M)^[k] f) x ∂M.prior) = 2 ^ k * ∫ x, f x ∂M.prior := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hE, _, hEB⟩ := iterate_attemptEnvelope_properties M k hf hpos hb
    have hcut := integral_attemptTest_restrict M 1 hE hEB
    rw [show {x | M.mass x < 1} = univ from eq_univ_of_forall M.mass_lt_one] at hcut
    simp only [Measure.restrict_univ] at hcut
    simp only [Function.iterate_succ_apply', attemptEnvelope] at *
    rw [integral_add (.of_bound hE.aestronglyMeasurable _ (ae_of_all _ hEB))
      (.of_bound (measurable_attemptTest M 1 hE).aestronglyMeasurable _ (ae_of_all _ (abs_attemptTest_le M 1 hEB))),
      hcut, ih, pow_succ]
    ring


/-- Joint measurability in cutoff and seed, allowing the input test to depend on the cutoff. -/
theorem measurable_attemptTest_joint (M : Model d) {F : ℝ → Point d → ℝ}
    (hF : Measurable (fun p : ℝ × Point d => F p.1 p.2)) :
    Measurable (fun p : ℝ × Point d => attemptTest M p.1 (F p.1) p.2) := by
  let a := fun z : (ℝ × Point d) × Point d => z.1.1
  let x := fun z : (ℝ × Point d) × Point d => z.1.2
  let y := fun z : (ℝ × Point d) × Point d => x z + z.2
  have ha : Measurable a := measurable_fst.comp measurable_fst
  have hx : Measurable x := measurable_snd.comp measurable_fst
  have hy : Measurable y := hx.add measurable_snd
  have hp := M.p_smooth.continuous.measurable
  have hα : Measurable (fun z => massAcceptance M (a z) (x z) (y z)) := Measurable.ite
    (measurableSet_lt (M.measurable_mass.comp hy) ha)
    (measurable_const.min ((hp.comp hy).div (hp.comp hx))) measurable_const
  have hm : Measurable (fun z : (ℝ × Point d) × Point d =>
      attemptPayoff M (a z) (F (a z)) (x z, z.2)) :=
    (hα.mul (hF.comp (ha.prodMk hy))).add ((measurable_const.sub hα).mul (hF.comp (ha.prodMk hx)))
  simpa only [attemptTest_eq_integral] using
    (hm.stronglyMeasurable.integral_prod_right' (ν := M.proposal)).measurable

theorem measurable_iterate_attemptTest_joint (M : Model d) (k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × Point d => ((attemptTest M p.1)^[k] f) p.2) := by
  induction k with
  | zero => exact hf.comp measurable_snd
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using
      measurable_attemptTest_joint M (F := fun a => (attemptTest M a)^[k] f) ih

/-- The cutoff may be correlated with the seed. If the seed law is bounded by c times
the prior, the expected k-attempt test is bounded by c 2^k times its prior mean. -/
theorem integral_randomCutoff_iterate_attemptTest_le (M : Model d) (k : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a : Ω → ℝ} {X : Ω → Point d}
    (ha : Measurable a) (hX : Measurable X) {c : ℝ≥0} (hμ : μ.map X ≤ c • M.prior)
    {f : Point d → ℝ} (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ ω, ((attemptTest M (a ω))^[k] f) (X ω) ∂μ) ≤ (c : ℝ) * 2 ^ k * ∫ x, f x ∂M.prior := by
  let E := (attemptEnvelope M)^[k] f
  obtain ⟨hE, hEp, hEB⟩ := iterate_attemptEnvelope_properties M k hf hpos hb
  have hEI : Integrable E M.prior := .of_bound hE.aestronglyMeasurable _ (ae_of_all _ hEB)
  have hK := (measurable_iterate_attemptTest_joint M k hf).comp (ha.prodMk hX)
  calc
    _ ≤ ∫ ω, E (X ω) ∂μ := integral_mono
      (.of_bound hK.aestronglyMeasurable B (ae_of_all _ fun ω => abs_iterate_attemptTest_le M (a ω) k hb _))
      (.of_bound (hE.comp hX).aestronglyMeasurable _ (ae_of_all _ fun ω => hEB _))
      (fun ω => iterate_attemptTest_le_envelope M (a ω) k hf hpos hb _)
    _ = ∫ x, E x ∂μ.map X := (integral_map hX.aemeasurable hE.aestronglyMeasurable).symm
    _ ≤ ∫ x, E x ∂(c • M.prior) := integral_mono_measure hμ (ae_of_all _ hEp) hEI.smul_measure_nnreal
    _ = _ := by rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      integral_iterate_attemptEnvelope M k hf hpos hb, mul_assoc]

/-- In particular, the same historical cutoff bound applies to the probability of every
Borel event in a replacement from a dominated seed. -/
theorem integral_randomCutoff_replacementTest_indicator_le (M : Model d)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {a : Ω → ℝ} {X : Ω → Point d}
    (ha : Measurable a) (hX : Measurable X) {c : ℝ≥0} (hμ : μ.map X ≤ c • M.prior)
    {s : Set (Point d)} (hs : MeasurableSet s) :
    (∫ ω, replacementTest M (a ω) (s.indicator 1) (X ω) ∂μ) ≤ (c : ℝ) * 2 ^ M.T * M.prior.real s := by
  have hb (x : Point d) : |s.indicator (1 : Point d → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [integral_indicator_one hs, replacementTest] using
    integral_randomCutoff_iterate_attemptTest_le M M.T ha hX hμ (measurable_one.indicator hs)
      (Set.indicator_nonneg (fun x _ => zero_le_one)) hb

end NestedSampling
