module

public import EvidenceTransitionQuadrature
public import EvidenceRecordedCutQuadrature
public import EvidenceEmpiricalTransition

/-! # A fitted empirical transition at a deterministic seed

The same original initialization supplies both the strict threshold and
the quadrature points. Only the test, seed and requested mass are fixed.
The population limit includes the rejection term.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Classical
namespace NestedSampling
variable {d n : ℕ} {a : ℝ}

/-- Weighted average on the fitted strict cut with the original divisor N. -/
def recordedCutAverage (M : Model d) (X : Label n → Point d) (a : ℝ) (g : Point d → ℝ) : ℝ :=
  (∑ i, if recordedPotentialCut (M.V ∘ X) a (M.V (X i)) then g (X i) else 0) / population n

private theorem normalized_convergence {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} {X Y : (n : ℕ) → Ω n → ℝ} {x y : ℝ}
    (hy : y ≤ 1)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {w | ε ≤ |X n w - x|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {w | ε ≤ |Y n w - y|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {w | ε ≤ |X n w / max 1 (Y n w) - x|}) atTop (𝓝 0) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 / max 1 p.2) (x,y) :=
    continuousAt_fst.div (continuousAt_const.max continuousAt_snd)
      (zero_lt_one.trans_le (le_max_left _ _)).ne'
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  have h := (hX δ hδ).add (hY δ hδ)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro w hw
  by_contra hn
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hn
  have he := hd (x := (X n w,Y n w)) (by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_lt hn.1 hn.2)
  simp only [Real.dist_eq, max_eq_left hy, div_one] at he
  exact he.not_ge hw

theorem recordedCutAverage_consistent (M : Model d) (ha : a ∈ Icc 0 1)
    {g : Point d → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ y, |g y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |recordedCutAverage M ω.1 a g -
      ∫ y, cutTest M a g y ∂M.prior|}) atTop (𝓝 0) := by
  have hs : MeasurableSet {y | M.mass y < a} := measurableSet_lt M.measurable_mass measurable_const
  have hm : Measurable (cutTest M a g) := hg.indicator hs
  have hi : Integrable (cutTest M a g) M.prior :=
    (Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hb)).indicator hs
  have h := (recordedCutQuadrature_sub_consistent M ((abs_nonneg _).trans (hb 0))
    (half_pos hε)).add (initial_liveMean_lln M.toSamplerData hm hi (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hw
  by_contra hn
  have h₁ : |recordedCutAverage M ω.1 a g -
      liveMean M.toSamplerData n ω 0 (cutTest M a g)| < ε/2 :=
    lt_of_not_ge fun he => hn (Or.inl ⟨a,ha,fun i => g (ω.1 i),fun _ => hb _,he⟩)
  have h₂ : |liveMean M.toSamplerData n ω 0 (cutTest M a g) - ∫ y, cutTest M a g y ∂M.prior| < ε/2 :=
    lt_of_not_ge fun he => hn (Or.inr he)
  exact (lt_of_le_of_lt (abs_sub_le _ _ _)
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))).not_ge hw

/-- Exact finite-cloud identity. The denominator retains the clipping of
the total move probability, including at the boundary value one. -/
theorem empiricalAttemptTest_eq_normalized (M : Model d) (X : Label n → Point d)
    (a : ℝ) (f : Point d → ℝ) (x : Point d) :
    empiricalAttemptTest M X a f x =
      f x + recordedCutAverage M X a (fun y =>
        priorMoveFactor M M.toSamplerData.proposalDensity x y * (f y-f x)) /
        max 1 (recordedCutAverage M X a (priorMoveFactor M M.toSamplerData.proposalDensity x)) := by
  let w := empiricalMoveWeight M X a x
  have hw : recordedCutAverage M X a (priorMoveFactor M M.toSamplerData.proposalDensity x) =
      ∑ i, w i := by
    rw [recordedCutAverage, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold w empiricalMoveWeight priorMoveFactor
    split <;> simp
  have hd : recordedCutAverage M X a (fun y =>
      priorMoveFactor M M.toSamplerData.proposalDensity x y * (f y-f x)) =
        ∑ i, w i * (f (X i) - f x) := by
    rw [recordedCutAverage, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold w empiricalMoveWeight priorMoveFactor
    split
    · ring
    · simp
  rw [hd, hw, empiricalAttemptTest_eq_increment]

/-- One normalized attempt converges at a fixed deterministic seed and test,
using only the original cloud to fit the strict cut and the transition. -/
theorem empiricalAttemptTest_consistent (M : Model d) (ha : a ∈ Icc 0 1) (x : Point d)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |empiricalAttemptTest M ω.1 a f x - attemptTest M a f x|}) atTop (𝓝 0) := by
  let D := M.toSamplerData
  let w := priorMoveFactor M D.proposalDensity x
  let g := fun y => w y * (f y-f x)
  have hm : Measurable w := measurable_priorMoveFactor M D.measurable_proposalDensity x
  have hw (y) : |w y| ≤ (D.proposalDensityBound : ℝ) / M.p x :=
    abs_priorMoveFactor_le M (q := D.proposalDensity) (Q := D.proposalDensityBound) (fun e => (abs_of_nonneg (D.proposalDensity_nonneg e)).trans_le
      (D.proposalDensity_le e)) x y
  have hg (y) : |g y| ≤ (D.proposalDensityBound : ℝ) / M.p x * (B+B) := by
    rw [show g y = w y * (f y-f x) from rfl,abs_mul]
    exact mul_le_mul (hw y) ((abs_sub ..).trans (add_le_add (hb y) (hb x)))
      (abs_nonneg _) ((abs_nonneg _).trans (hw y))
  have ht := admitted_prior_quadrature_le_one M D.measurable_proposalDensity
    D.proposalDensity_nonneg D.proposal_eq_withDensity a x
  have he := attemptTest_eq_prior_quadrature M D.measurable_proposalDensity
    D.proposalDensity_nonneg D.proposal_eq_withDensity a x hf hb
  simp only [empiricalAttemptTest_eq_normalized, he, add_sub_add_left_eq_sub]
  exact normalized_convergence (μ := runLaw M.toSamplerData)
    (X := fun n ω => recordedCutAverage M ω.1 a g)
    (Y := fun n ω => recordedCutAverage M ω.1 a w)
    ht (recordedCutAverage_consistent M ha (g := g) (hm.mul (hf.sub_const (f x))) hg)
    (recordedCutAverage_consistent M ha hm hw) ε hε

end NestedSampling
