module

public import EvidenceCompactAverages
public import EvidenceVaryingCutAverage

/-! # Compact seed consistency for the clipped empirical Metropolis attempt

The value of the test at the seed is a separate bounded real parameter.
This preserves discontinuous tests and includes all holding probabilities.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
namespace NestedSampling
variable {d : ℕ}

theorem SamplerData.continuous_proposalDensity (D : SamplerData d) :
    Continuous D.proposalDensity := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  unfold proposalDensity
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact hc.comp ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt D.S)⁻¹)).continuous)

private theorem clipped_error (X Y x y : ℝ) (hy : y ≤ 1) :
    |X / max 1 Y - x| ≤ |X-x| + |x| * |Y-y| := by
  let t := max 1 Y
  have ht : 1 ≤ t := le_max_left ..
  have hd : |t-1| ≤ |Y-y| := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left (abs_nonneg _))
      (sub_le_iff_le_add.mp ((sub_le_sub_left hy Y).trans (le_abs_self _))))
  rw [show max 1 Y = t from rfl, div_sub' (zero_lt_one.trans_le ht).ne',
    abs_div, abs_of_pos (zero_lt_one.trans_le ht)]
  apply (div_le_self (abs_nonneg _) ht).trans
  rw [show X - t * x = (X-x) - x * (t-1) by ring]
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

private theorem compact_clipped {T : Type*} [MetricSpace T] [SecondCountableTopology T]
    [CompactSpace T] (M : Model d) {a : ℝ} (ha : a ∈ Icc 0 1)
    {b : ℕ → ℝ} (hbmem : ∀ n, b n ∈ Icc 0 1) (hlim : Tendsto b atTop (𝓝 a))
    {G W : T → Point d → ℝ} (hm : ∀ z, Measurable (G z)) (hc : ∀ y, Continuous (fun z => G z y))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z y, |G z y| ≤ B)
    (hm' : ∀ z, Measurable (W z)) (hc' : ∀ y, Continuous (fun z => W z y))
    {C : ℝ} (hb' : ∀ z y, |W z y| ≤ C)
    (hw : ∀ z, (∫ y, cutTest M a (W z) y ∂M.prior) ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ z : T,
      ε ≤ |recordedCutAverage M ω.1 (b n) (G z) /
        max 1 (recordedCutAverage M ω.1 (b n) (W z)) -
        ∫ y, cutTest M a (G z) y ∂M.prior|}) atTop (𝓝 0) := by
  let η := ε / (1+B)
  have hη : 0 < η := by unfold η; positivity
  have h := (recordedCutAverage_compact M (a := a) (b := b)
    (fun {_} hg {_} h => recordedCutAverage_consistent_of_tendsto M ha hbmem hlim hg h) hm hc hb η hη).add
    (recordedCutAverage_compact M (a := a) (b := b)
      (fun {_} hg {_} h => recordedCutAverage_consistent_of_tendsto M ha hbmem hlim hg h) hm' hc' hb' η hη)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun _ => (measure_mono ?_).trans (measure_union_le _ _))
  rintro ω ⟨z,hz⟩
  by_contra hn
  simp only [mem_union,mem_ofPred_eq,not_or,not_exists,not_le] at hn
  have hbound : |∫ y, cutTest M a (G z) y ∂M.prior| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := M.prior)
      (f := cutTest M a (G z)) (C := B) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, cutTest]; split
        · exact hb z y
        · simpa using hB)
  apply (not_lt_of_ge hz)
  apply (clipped_error _ _ _ _ (hw z)).trans_lt
  calc
    _ < η + B * η := add_lt_add_of_lt_of_le (hn.1 z)
      (mul_le_mul hbound (hn.2 z).le (abs_nonneg _) hB)
    _ = ε := by unfold η; field_simp

theorem empiricalAttemptTest_compact_consistent_varying (M : Model d)
    {a : ℝ} (ha : a ∈ Icc 0 1) {b : ℕ → ℝ} (hbmem : ∀ n, b n ∈ Icc 0 1)
    (hlim : Tendsto b atTop (𝓝 a)) {K : Set (Point d)} (hK : IsCompact K)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ y, |f y| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ x ∈ K,
      ε ≤ |empiricalAttemptTest M ω.1 (b n) f x - attemptTest M a f x|}) atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨x₀,_,hmin⟩ := hK.exists_isMinOn h M.p_smooth.continuous.continuousOn
  let D := M.toSamplerData
  let T := K × Icc (-B) B
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let W := fun z : T => priorMoveFactor M D.proposalDensity z.1
  let G := fun z : T => fun y => W z y * (f y - z.2.val)
  let C := (D.proposalDensityBound : ℝ) / M.p x₀
  have hc : 0 ≤ C := div_nonneg (NNReal.coe_nonneg _) (M.p_pos _).le
  have hB := (abs_nonneg _).trans (hb 0)
  have hm (z : T) : Measurable (W z) :=
    measurable_priorMoveFactor M D.measurable_proposalDensity _
  have hw (z : T) (y) : |W z y| ≤ C :=
    (abs_priorMoveFactor_le M (q := D.proposalDensity) (Q := D.proposalDensityBound)
      (fun e => (abs_of_nonneg (D.proposalDensity_nonneg e)).trans_le
        (D.proposalDensity_le e)) z.1 y).trans
      (div_le_div_of_nonneg_left (NNReal.coe_nonneg _) (M.p_pos _) (hmin z.1.property))
  have hg (z : T) (y) : |G z y| ≤ C*(B+B) := by
    unfold G
    rw [abs_mul]
    exact mul_le_mul (hw z y) ((abs_sub ..).trans (add_le_add (hb y)
      (abs_le.mpr z.2.property))) (abs_nonneg _) hc
  have hx : Continuous (fun z : T => z.1.val) := continuous_subtype_val.comp continuous_fst
  have hcont (y) : Continuous (fun z => W z y) :=
    (D.continuous_proposalDensity.comp (continuous_const.sub hx)).div
      ((M.p_smooth.continuous.comp hx).max continuous_const)
      (fun z => ((M.p_pos z.1.val).trans_le (le_max_left _ _)).ne')
  have hval : Continuous (fun z : T => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hl := compact_clipped M ha hbmem hlim (G := G) (W := W)
    (fun z => (hm z).mul (hf.sub_const _)) (fun y => (hcont y).mul (continuous_const.sub hval))
    (by positivity : 0 ≤ C*(B+B)) hg hm hcont hw
    (fun z => admitted_prior_quadrature_le_one M D.measurable_proposalDensity
      D.proposalDensity_nonneg D.proposal_eq_withDensity a z.1) ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le)
  intro n
  apply measure_mono
  rintro ω ⟨x,hxK,hbad⟩
  refine ⟨(⟨x,hxK⟩,⟨f x,abs_le.mp (hb x)⟩),?_⟩
  rw [empiricalAttemptTest_eq_normalized, attemptTest_eq_prior_quadrature M
    D.measurable_proposalDensity D.proposalDensity_nonneg D.proposal_eq_withDensity a x hf hb,
    add_sub_add_left_eq_sub] at hbad
  exact hbad

theorem empiricalAttemptTest_compact_consistent (M : Model d) {a : ℝ} (ha : a ∈ Icc 0 1)
    {K : Set (Point d)} (hK : IsCompact K) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ y, |f y| ≤ B) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ∃ x ∈ K,
      ε ≤ |empiricalAttemptTest M ω.1 a f x - attemptTest M a f x|}) atTop (𝓝 0) :=
  empiricalAttemptTest_compact_consistent_varying M ha (fun _ => ha)
    tendsto_const_nhds hK hf hb ε hε

end NestedSampling
