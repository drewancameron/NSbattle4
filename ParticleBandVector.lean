module

public import ParticleBandFluctuation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Joint transfer from one scalar limit to a vector of continuous images

Each row has its own probability space. A weak limit for one scalar
statistic passes to any finite vector of statistics that are within a
vanishing error in probability of continuous functions of that scalar.
The limit is the image of the scalar law under the graph map, so every
coordinate is driven by the same limiting variable. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace ParticleReview.Shrinking

set_option backward.isDefEq.respectTransparency.types false in
/-- Slutsky's comparison on row-dependent probability spaces. If `U n`
converges in distribution and `V n - U n` tends to zero in probability on
each row's own space, then `V n` has the same limit. The proof tests
against bounded Lipschitz functions. -/
theorem band_sub_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {E : Type*} [MeasurableSpace E] [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [BorelSpace E]
    {U V : ∀ n, Ω n → E} {Z : Ω' → E}
    (hU : TendstoInDistribution U atTop Z μ ν)
    (hV : ∀ n, AEMeasurable (V n) (μ n))
    (hUV : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {ω | ε ≤ ‖V n ω - U n ω‖}) atTop (𝓝 0)) :
    TendstoInDistribution V atTop Z μ ν := by
  have hZ : AEMeasurable Z ν := hU.aemeasurable_limit
  have hUm : ∀ n, AEMeasurable (U n) (μ n) := hU.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hV, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂((μ n).map (V n))) atTop (𝓝 (∫ ω, F ω ∂(ν.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨C, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    simp
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in atTop,
      |∫ ω, F ω ∂((μ n).map (V n)) - ∫ ω, F ω ∂(ν.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  have h_le n : |∫ ω, F ω ∂((μ n).map (V n)) - ∫ ω, F ω ∂(ν.map Z)|
      ≤ L * (ε / 2) + C * (μ n).real {ω | ε / 2 ≤ ‖V n ω - U n ω‖}
        + |∫ ω, F ω ∂((μ n).map (U n)) - ∫ ω, F ω ∂(ν.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂((μ n).map (V n))) (∫ ω, F ω ∂((μ n).map (U n)))
      (∫ ω, F ω ∂(ν.map Z))).trans ?_
    gcongr
    have hVn : AEMeasurable (V n) (μ n) := hV n
    have hUn : AEMeasurable (U n) (μ n) := hUm n
    have hFV : AEMeasurable (fun x ↦ F (V n x)) (μ n) :=
      hF_cont.measurable.comp_aemeasurable hVn
    have hFU : AEMeasurable (fun x ↦ F (U n x)) (μ n) :=
      hF_cont.measurable.comp_aemeasurable hUn
    have hnorm : AEMeasurable (fun x ↦ ‖V n x - U n x‖) (μ n) :=
      continuous_norm.measurable.comp_aemeasurable (hVn.sub hUn)
    have h_int_V : Integrable (fun x ↦ F (V n x)) (μ n) := by
      refine Integrable.of_bound hFV.aestronglyMeasurable (‖F x₀‖ + C) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (V n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (V n a)) (F x₀)).trans hF_bounded
    have h_int_U : Integrable (fun x ↦ F (U n x)) (μ n) := by
      refine Integrable.of_bound hFU.aestronglyMeasurable (‖F x₀‖ + C) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (U n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (U n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (V n a) - F (U n a)‖) (μ n) :=
      (h_int_V.sub h_int_U).norm
    rw [integral_map hVn hF_cont.aestronglyMeasurable,
      integral_map hUn hF_cont.aestronglyMeasurable,
      ← integral_sub h_int_V h_int_U, ← Real.norm_eq_abs]
    calc ‖∫ a, F (V n a) - F (U n a) ∂(μ n)‖
    _ ≤ ∫ a, ‖F (V n a) - F (U n a)‖ ∂(μ n) := norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖V n x - U n x‖ < ε / 2}, ‖F (V n a) - F (U n a)‖ ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖V n x - U n x‖}, ‖F (V n a) - F (U n a)‖ ∂(μ n) := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt hnorm aemeasurable_const
    _ ≤ ∫ a in {x | ‖V n x - U n x‖ < ε / 2}, L * (ε / 2) ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖V n x - U n x‖}, C ∂(μ n) := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt hnorm aemeasurable_const
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert hF_bounded _ _
    _ = L * (ε / 2) * (μ n).real {x | ‖V n x - U n x‖ < ε / 2}
        + C * (μ n).real {ω | ε / 2 ≤ ‖V n ω - U n ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + C * (μ n).real {ω | ε / 2 ≤ ‖V n ω - U n ω‖} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + C * (μ n).real {ω | ε / 2 ≤ ‖V n ω - U n ω‖}
        + |∫ ω, F ω ∂((μ n).map (U n)) - ∫ ω, F ω ∂(ν.map Z)|) atTop (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + C * (μ n).real {ω | ε / 2 ≤ ‖V n ω - U n ω‖}
        + |∫ ω, F ω ∂((μ n).map (U n)) - ∫ ω, F ω ∂(ν.map Z)|) atTop
        (𝓝 (L * ε / 2 + C * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · exact hUV (ε / 2) (by positivity)
    · replace hU := hU.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hU
      simpa [tendsto_iff_dist_tendsto_zero] using! hU F ⟨C, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn

/-- Joint transfer. If `X n` converges in distribution to `ν` and each
coordinate `Y n · i` is within a vanishing error in probability of the
continuous image `f i (X n ·)`, then the pair `(X n, Y n)` converges in
distribution to the law of `z ↦ (z, (f i z)_i)` under `ν`. All coordinates
of the limit are functions of the one limiting variable. -/
theorem band_vector_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → ℝ} {m : ℕ} {Y : ∀ n, Ω n → Fin m → ℝ} {f : Fin m → ℝ → ℝ}
    (hX : ∀ n, Measurable (X n))
    (hd : TendstoInDistribution X atTop id μ ν)
    (hm : ∀ n i, Measurable (fun ω => Y n ω i))
    (hf : ∀ i, Continuous (f i))
    (hp : ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {ω | ε ≤ |Y n ω i - f i (X n ω)|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => (X n ω, Y n ω)) atTop
      (fun z => (z, fun i => f i z)) μ ν := by
  have hg : Continuous (fun z : ℝ => (z, fun i => f i z)) :=
    continuous_id.prodMk (continuous_pi hf)
  have hU : TendstoInDistribution (fun n ω => (X n ω, fun i => f i (X n ω))) atTop
      (fun z : ℝ => (z, fun i => f i z)) μ ν := hd.continuous_comp hg
  refine band_sub_transfer hU
    (fun n => ((hX n).prodMk (measurable_pi_iff.2 (hm n))).aemeasurable) ?_
  intro ε hε
  have hsum : Tendsto (fun n => ∑ i, (μ n).real {ω | ε ≤ |Y n ω i - f i (X n ω)|})
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hp i ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun n => measureReal_nonneg) (fun n => ?_)
  refine (measureReal_mono
    (?_ : _ ⊆ ⋃ i, {ω | ε ≤ |Y n ω i - f i (X n ω)|})).trans
    (measureReal_iUnion_fintype_le _)
  intro ω hω
  by_contra hc
  have h : ∀ i, |Y n ω i - f i (X n ω)| < ε := by
    intro i
    by_contra hi
    exact hc (mem_iUnion.2 ⟨i, not_lt.1 hi⟩)
  have hlt : ‖(X n ω, Y n ω) - (X n ω, fun i => f i (X n ω))‖ < ε := by
    rw [Prod.mk_sub_mk, Prod.norm_mk, sub_self, norm_zero]
    exact max_lt hε ((pi_norm_lt_iff hε).2 fun i => by
      simpa [Real.norm_eq_abs] using h i)
  exact absurd hω (not_le.2 hlt)

end ParticleReview.Shrinking
