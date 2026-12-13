module

public import EvidenceEmpiricalTransitionLimit

/-! # Uniform recorded-cut quadrature for compact parameter families

Continuity in the parameter is pointwise in the anchor. A local oscillation
envelope is measurable by separability and small in prior mean by dominated
convergence. A finite cover then suffices on the same recorded cloud.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Classical
namespace NestedSampling
variable {d n : ℕ} {T : Type*} [MetricSpace T] [SecondCountableTopology T]

private theorem local_bracket (M : Model d) {G : T → Point d → ℝ}
    (hm : ∀ z, Measurable (G z)) (hc : ∀ y, Continuous (fun z => G z y))
    {B : ℝ} (hb : ∀ z y, |G z y| ≤ B) (p : T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : Point d → ℝ, Measurable D ∧ (∀ y, |D y| ≤ B+B) ∧
      (∫ y, D y ∂M.prior) < ε ∧ ∀ z ∈ Metric.ball p δ, ∀ y, |G z y - G p y| ≤ D y := by
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let S := fun i => Metric.ball p (r i)
  have : ∀ i, Nonempty (S i) := fun i => ⟨⟨p,Metric.mem_ball_self (hr i)⟩⟩
  let D := fun i y => ⨆ z : S i, |G z y - G p y|
  have bd (i y) : BddAbove (range (fun z : S i => |G z y - G p y|)) :=
    ⟨B+B,forall_mem_range.mpr fun z => (abs_sub ..).trans (add_le_add (hb z y) (hb p y))⟩
  have hD (i) : Measurable (D i) := by
    let A := range (denseSeq (S i))
    have hA : Dense A := denseRange_denseSeq _
    have : Countable A := (countable_range (denseSeq (S i))).to_subtype
    have he : D i = fun y => ⨆ z : A, |G z.val y - G p y| := by
      funext y
      exact (hA.ciSup (((hc y).comp continuous_subtype_val).sub continuous_const |>.abs)
        (bd i y)).symm
    rw [he]
    exact Measurable.iSup fun z => continuous_abs.measurable.comp ((hm _).sub (hm p))
  have hd0 (i y) : 0 ≤ D i y := Real.iSup_nonneg fun _ : S i => abs_nonneg _
  have hd (i y) : |D i y| ≤ B+B := by
    rw [abs_of_nonneg (hd0 ..)]
    exact ciSup_le fun z => (abs_sub ..).trans (add_le_add (hb z y) (hb p y))
  have hlim (y) : Tendsto (fun i => D i y) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨δ,hδ,he⟩ := (Metric.continuousAt_iff (a := p)).mp (hc y).continuousAt
      (η/2) (half_pos hη)
    filter_upwards [ht.eventually_lt_const hδ] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hd0 ..)]
    refine lt_of_le_of_lt (ciSup_le fun z => ?_) (half_lt_self hη)
    exact (he ((Metric.mem_ball.mp z.2).trans hi)).le
  have hint := tendsto_integral_of_dominated_convergence (μ := M.prior)
    (F := D) (f := fun _ => (0:ℝ)) (fun _ => B+B)
    (fun i => (hD i).aestronglyMeasurable) (integrable_const _)
    (fun i => ae_of_all _ (hd i)) (ae_of_all _ hlim)
  rw [integral_zero] at hint
  obtain ⟨i,hi⟩ := (hint.eventually_lt_const hε).exists
  exact ⟨r i,hr i,D i,hD i,hd i,hi,
    fun z hz y => le_ciSup (bd i y) (⟨z,hz⟩ : S i)⟩

private theorem recordedCutAverage_diff_le (M : Model d) (X : Label n → Point d) (a : ℝ)
    {f g D : Point d → ℝ} (h : ∀ y, |f y - g y| ≤ D y) :
    |recordedCutAverage M X a f - recordedCutAverage M X a g| ≤ recordedCutAverage M X a D := by
  have hp : 0 < population n := by unfold population; positivity
  rw [recordedCutAverage, recordedCutAverage, recordedCutAverage, ← sub_div,
    abs_div, abs_of_pos hp, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split
  · exact h _
  · simp

private theorem priorCutAverage_diff_le (M : Model d) (a : ℝ)
    {f g D : Point d → ℝ} (hf : Measurable f) (hg : Measurable g) (hD : Measurable D)
    {B : ℝ} (bf : ∀ y, |f y| ≤ B) (bg : ∀ y, |g y| ≤ B) (bD : ∀ y, |D y| ≤ B+B)
    (h : ∀ y, |f y - g y| ≤ D y) :
    |(∫ y, cutTest M a f y ∂M.prior) - ∫ y, cutTest M a g y ∂M.prior| ≤ ∫ y, D y ∂M.prior := by
  have hi {v : Point d → ℝ} (hv : Measurable v) (bv : ∀ y, |v y| ≤ B) :
      Integrable (cutTest M a v) M.prior :=
    (Integrable.of_bound hv.aestronglyMeasurable B (ae_of_all _ bv)).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  rw [← integral_sub (hi hf bf) (hi hg bg)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (Integrable.of_bound hD.aestronglyMeasurable (B+B) (ae_of_all _ bD))
  filter_upwards with y
  unfold cutTest
  split
  · exact h y
  · simpa using (abs_nonneg _).trans (h y)

/-- The same fitted cut is used for all parameters. Only the pointwise
input for deterministic anchor tests is needed, including for varying masses. -/
theorem recordedCutAverage_compact [CompactSpace T] (M : Model d)
    {a : ℝ} {b : ℕ → ℝ}
    (hpt : ∀ {g : Point d → ℝ}, Measurable g → ∀ {C : ℝ}, (∀ y, |g y| ≤ C) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |recordedCutAverage M ω.1 (b n) g -
          ∫ y, cutTest M a g y ∂M.prior|}) atTop (𝓝 0))
    {G : T → Point d → ℝ} (hm : ∀ z, Measurable (G z))
    (hc : ∀ y, Continuous (fun z => G z y)) {B : ℝ} (hb : ∀ z y, |G z y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ z : T,
      ε ≤ |recordedCutAverage M ω.1 (b n) (G z) -
        ∫ y, cutTest M a (G z) y ∂M.prior|}) atTop (𝓝 0) := by
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  choose δ hδ D hmD hbD hiD hnear using fun p => local_bracket M hm hc hb p hη
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover (fun p => Metric.ball p (δ p))
    (fun _ => Metric.isOpen_ball) (fun p _ => mem_iUnion.mpr ⟨p,Metric.mem_ball_self (hδ p)⟩)
  let P := fun g => ∫ y, cutTest M a g y ∂M.prior
  let bad := fun n (p : T) => {ω : Noise M.toSamplerData n |
    η ≤ |recordedCutAverage M ω.1 (b n) (G p) - P (G p)| ∨
    η ≤ |recordedCutAverage M ω.1 (b n) (D p) - P (D p)|}
  have hbad (p : T) (_ : p ∈ S) :
      Tendsto (fun n => runLaw M.toSamplerData n (bad n p)) atTop (𝓝 0) := by
    have h := (hpt (hm p) (hb p) η hη).add (hpt (hmD p) (hbD p) η hη)
    rw [add_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun _ => measure_union_le _ _)
  have hs := tendsto_finsetSum S hbad
  simp only [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  refine le_trans (measure_mono ?_) (measure_biUnion_finset_le S (bad n))
  rintro ω ⟨z,hz⟩
  obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp (hS (mem_univ z))
  apply mem_iUnion₂.mpr
  refine ⟨p,hp,?_⟩
  by_contra hn
  simp only [bad, mem_ofPred_eq, not_or, not_le] at hn
  have hD0 (y) := (abs_nonneg _).trans (hnear p z hzp y)
  have hD : P (D p) ≤ ∫ y, D p y ∂M.prior := by
    have hi := Integrable.of_bound (μ := M.prior) (hmD p).aestronglyMeasurable
      (B+B) (ae_of_all _ (hbD p))
    exact integral_mono (hi.indicator (measurableSet_lt M.measurable_mass measurable_const))
      hi (fun y => by change cutTest M a (D p) y ≤ _; unfold cutTest; split <;> simp [hD0])
  let A := recordedCutAverage M ω.1 (b n)
  have he : |A (G z) - P (G z)| ≤ A (D p) + η + ∫ y, D p y ∂M.prior := by
    refine (abs_sub_le _ (P (G p)) _).trans (add_le_add ?_ ?_)
    · exact (abs_sub_le _ (A (G p)) _).trans (add_le_add
        (recordedCutAverage_diff_le M ω.1 (b n) (hnear p z hzp)) hn.1.le)
    · rw [abs_sub_comm]
      exact priorCutAverage_diff_le M a (hm z) (hm p) (hmD p) (hb z) (hb p) (hbD p)
        (hnear p z hzp)
  have h₁ : A (D p) - P (D p) < η := (le_abs_self _).trans_lt hn.2
  have h₂ : ε ≤ |A (G z) - P (G z)| := hz
  have h₃ : ε = 4*η := by unfold η; ring
  linarith only [he, h₁, h₂, h₃, hD, hiD p]

end NestedSampling
