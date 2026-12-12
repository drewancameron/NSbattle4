module

public import FluidUniqueness
public import MetropolisBirth
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # From bounded continuous weak inflow to measure identification -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace NestedSampling
variable {d : ℕ}

/-- A finite measure assembled by integrating a probability-valued birth kernel
over successive times. Its values agree with all bounded continuous tests, which
determine the measure and hence the same integral on bounded Borel tests. -/
theorem measure_eq_prior_add_births (M : Model d) (β : Kernel ℝ (Point d))
    [IsMarkovKernel β] (μ : Measure (Point d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ f : Point d →ᵇ ℝ, (∫ x, f x ∂μ) = (∫ x, f x ∂M.prior) +
      ∫ s in 0..t, ∫ x, f x ∂β s) :
    μ = M.prior + (β ∘ₖ Kernel.const Unit (volume.restrict (Ioc 0 t))) () := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let Q := (β ∘ₖ Kernel.const Unit (volume.restrict (Ioc 0 t))) ()
  have iP : Integrable (fun x => f x) M.prior := f.integrable M.prior
  have iQ : Integrable (fun x => f x) Q := f.integrable Q
  rw [h, integral_add_measure iP iQ, Kernel.integral_comp iQ,
    Kernel.const_apply, intervalIntegral.integral_of_le ht]

private def scoreData (M : Model d) : SamplerData d :=
  { M.toSamplerData with
    likelihood := fun x => 1 - M.mass x
    likelihood_nonneg := fun x => sub_nonneg.mpr (M.mass_lt_one x).le
    likelihood_measurable := measurable_const.sub M.measurable_mass }

private theorem scorePower_markov (M : Model d) (a : ℝ) (k : ℕ) :
    IsMarkovKernel (metropolisKernel (scoreData M) (1-a) ^ k) := by
  let K := metropolisKernel (scoreData M) (1-a)
  change IsMarkovKernel (K ^ k)
  induction k with
  | zero => change IsMarkovKernel (Kernel.id : Kernel (Point d) (Point d)); infer_instance
  | succ k ih => rw [pow_succ]; change IsMarkovKernel ((K ^ k) ∘ₖ K); infer_instance

private theorem scoreKernel_integral (M : Model d) (a : ℝ) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (x : Point d) :
    (∫ y, f y ∂(metropolisKernel (scoreData M) (1-a) ^ k) x) =
      ((attemptTest M a)^[k] f) x := by
  let K := metropolisKernel (scoreData M) (1-a)
  change (∫ y, f y ∂(K ^ k) x) = _
  induction k generalizing x with
  | zero => exact integral_dirac f x
  | succ k ih =>
    let : IsMarkovKernel (K ^ k) := scorePower_markov M a k
    have hm := measurable_iterate_attemptTest M a k hf
    have hB := abs_iterate_attemptTest_le M a k hb
    rw [pow_succ, Function.iterate_succ_apply']
    change (∫ y, f y ∂((K ^ k) ∘ₖ K) x) = _
    rw [Kernel.integral_comp (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb))]
    simp only [ih]
    rw [integral_metropolisKernel (scoreData M) (1-a) x _ hm hB]
    simp only [scoreData, Model.toSamplerData, attemptTest, Model.proposal, acceptanceProbability,
      sub_lt_sub_iff_left, M.p_pos, and_true, true_and, SamplerData.proposal]

private def birthMeasure (M : Model d) (a : ℝ) (ν : Measure (Point d)) : Measure (Point d) :=
  ((metropolisKernel (scoreData M) (1-a) ^ M.T) ∘ₖ
    Kernel.const Unit (ν.restrict {x | M.mass x < a})) ()

private theorem birthMeasure_prob (M : Model d) (a : ℝ) (ν : Measure (Point d)) [IsFiniteMeasure ν]
    (hu : ν.real {x | M.mass x < a} = 1) : IsProbabilityMeasure (birthMeasure M a ν) := by
  let := scorePower_markov M a M.T
  have ht : IsProbabilityMeasure (ν.restrict {x | M.mass x < a}) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (ENNReal.toReal_eq_one_iff _).mp hu
  unfold birthMeasure
  infer_instance

private theorem birthMeasure_integral (M : Model d) (a : ℝ) (ν : Measure (Point d)) [IsFiniteMeasure ν]
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ y, f y ∂birthMeasure M a ν) = ∫ x, cutTest M a (replacementTest M a f) x ∂ν := by
  let := scorePower_markov M a M.T
  have hc (g : Point d → ℝ) : cutTest M a g = {x | M.mass x < a}.indicator g := rfl
  rw [birthMeasure, Kernel.integral_comp (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)),
    Kernel.const_apply, hc, integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
  exact integral_congr_ae (ae_of_all _ (scoreKernel_integral M a M.T hf hb))

private theorem exists_birthKernel (M : Model d) {ν : ℝ → Measure (Point d)} {q : ℝ → ℝ}
    {H : ℝ} (hH : 0 ≤ H)
    (hν : Measurable (fun s : Icc 0 H => ν s))
    (hq : Measurable (fun s : Icc 0 H => q s))
    (hfin : ∀ s ∈ Icc 0 H, IsFiniteMeasure (ν s))
    (hmass : ∀ s ∈ Icc 0 H, (ν s).real univ = 1 + s)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1) :
    ∃ β : Kernel ℝ (Point d), IsMarkovKernel β ∧
      ∀ s ∈ Icc 0 H, ∀ f : Point d → ℝ, Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
        (∫ y, f y ∂β s) = ∫ x, cutTest M (q s) (replacementTest M (q s) f) x ∂ν s := by
  let p := projIcc 0 H hH
  let K : Kernel ℝ (Point d) := ⟨fun s => ν (p s), hν.comp continuous_projIcc.measurable⟩
  have hK (s : ℝ) : K s = ν (p s) := rfl
  let : IsFiniteKernel K := by
    refine ⟨ENNReal.ofReal (1+H), ENNReal.ofReal_lt_top, fun s => ?_⟩
    let := hfin (p s) (p s).2
    rw [hK, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply ENNReal.ofReal_le_ofReal
    change (ν (p s)).real univ ≤ _
    rw [hmass _ (p s).2]
    linarith [(p s).2.2]
  let a := fun s => q (p s)
  have ha : Measurable a := hq.comp continuous_projIcc.measurable
  let B := fun s => birthMeasure M (a s) (K s)
  have hprob (s : ℝ) : IsProbabilityMeasure (B s) :=
    birthMeasure_prob M (a s) (K s) (hunit _ (p s).2)
  have hB : Measurable B := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    let g := A.indicator (1 : Point d → ℝ)
    have hg : Measurable g := measurable_one.indicator hA
    have hgb (x) : |g x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [g, hx]
    have hj : Measurable (fun w : ℝ × Point d =>
        cutTest M (a w.1) (replacementTest M (a w.1) g) w.2) :=
      Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd) (ha.comp measurable_fst))
        ((measurable_iterate_attemptTest_joint M M.T hg).comp ((ha.comp measurable_fst).prodMk measurable_snd))
        measurable_const
    have hi := (hj.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable.ennreal_ofReal
    convert hi using 1
    funext s
    change B s A = ENNReal.ofReal (∫ x, cutTest M (a s) (replacementTest M (a s) g) x ∂K s)
    rw [← birthMeasure_integral M _ _ hg hgb, ← ENNReal.ofReal_toReal (measure_ne_top (B s) A)]
    congr 1
    exact (integral_indicator_one (μ := B s) hA).symm
  refine ⟨⟨B, hB⟩, ⟨hprob⟩, ?_⟩
  intro s hs f hf C hb
  change (∫ y, f y ∂birthMeasure M (q (p s)) (ν (p s))) = _
  have heq : (p s : ℝ) = s := congrArg Subtype.val (projIcc_of_mem hH hs)
  rw [heq]
  let := hfin s hs
  exact birthMeasure_integral M _ _ hf hb

/-- The bounded-continuous weak equation D1 (5) implies the bounded-Borel
equation (10). Both measurability hypotheses concern only the closed horizon. -/
theorem borelInflow_of_weak (M : Model d) {ν : ℝ → Measure (Point d)} {q : ℝ → ℝ}
    {H : ℝ} (hH : 0 ≤ H)
    (hν : Measurable (fun s : Icc 0 H => ν s))
    (hq : Measurable (fun s : Icc 0 H => q s))
    (hfin : ∀ s ∈ Icc 0 H, IsFiniteMeasure (ν s))
    (hmass : ∀ s ∈ Icc 0 H, (ν s).real univ = 1 + s)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1)
    (hweak : ∀ t ∈ Icc 0 H, ∀ f : Point d →ᵇ ℝ,
      (∫ x, f x ∂ν t) = (∫ x, f x ∂M.prior) +
        ∫ s in 0..t, ∫ x, cutTest M (q s) (replacementTest M (q s) f) x ∂ν s) :
    BorelInflow M H ν q := by
  obtain ⟨β, hβ, htest⟩ := exists_birthKernel M hH hν hq hfin hmass hunit
  refine ⟨hfin, hmass, ?_⟩
  intro t ht
  let := hfin t ht
  let Q := (β ∘ₖ Kernel.const Unit (volume.restrict (Ioc 0 t))) ()
  have hQ : ν t = M.prior + Q := by
    apply measure_eq_prior_add_births M β (ν t) ht.1
    intro f
    rw [hweak t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro s hs
    exact (htest s ⟨hs.1, hs.2.trans ht.2⟩ f f.continuous.measurable ‖f‖
      (fun x => by simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm x)).symm
  intro f hf hb
  have hB (x) : |f x| ≤ 1 := by simpa only [abs_of_nonneg (hb x).1] using (hb x).2
  have heq (s : ℝ) (hs : s ∈ Icc 0 t) := htest s ⟨hs.1, hs.2.trans ht.2⟩ f hf 1 hB
  have hI : Integrable f Q := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hB)
  have hI' : Integrable f M.prior := .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ hB)
  have htime : IntegrableOn (fun s => ∫ x, f x ∂β s) (Ioc 0 t) := by
    exact Integrable.of_bound hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable 1
      (ae_of_all _ fun s => by simpa using norm_integral_le_of_norm_le_const (μ := β s) (f := f) (ae_of_all _ hB))
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
    exact htime.congr (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
                          exact heq s ⟨hs.1.le, hs.2⟩)
  · calc
      (∫ x, f x ∂ν t) = (∫ x, f x ∂M.prior) + ∫ x, f x ∂Q := by rw [hQ, integral_add_measure hI' hI]
      _ = (∫ x, f x ∂M.prior) + ∫ s in 0..t, ∫ x, f x ∂β s := by
        rw [Kernel.integral_comp hI, Kernel.const_apply, intervalIntegral.integral_of_le ht.1]
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.1]
        exact heq

/-- Narrow continuity of finite records implies Borel measurability of the
measure-valued path, in the sigma-algebra generated by evaluations on Borel sets. -/
theorem measurable_of_narrow_records {H : ℝ} (ν : ℝ → Measure (Point d))
    (hfin : ∀ s ∈ Icc 0 H, IsFiniteMeasure (ν s))
    (hn : ∀ f : Point d →ᵇ ℝ, Continuous (fun s : Icc 0 H => ∫ x, f x ∂ν s)) :
    Measurable (fun s : Icc 0 H => ν s) := by
  let μ := fun s : Icc 0 H => ν s
  have _inst (s : Icc 0 H) : IsFiniteMeasure (μ s) := hfin _ s.2
  have hm (g : Point d →ᵇ ℝ≥0) : Measurable (fun s => ∫⁻ x, (g x : ℝ≥0∞) ∂μ s) := by
    let g' : Point d →ᵇ ℝ := ⟨⟨fun x => (g x : ℝ), NNReal.continuous_coe.comp g.continuous⟩,
      g.map_bounded'⟩
    convert (hn g').measurable.ennreal_ofReal using 1
    funext s
    rw [← ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (μ s) g).ne,
      BoundedContinuousFunction.toReal_lintegral_coe_eq_integral]
    rfl
  change Measurable μ
  apply Measurable.measure_of_isPiSystem (S := {F : Set (Point d) | IsClosed F})
    (by rw [BorelSpace.measurable_eq (α := Point d), borel_eq_generateFrom_isClosed]) isPiSystem_isClosed
  · intro F hF
    apply ENNReal.measurable_of_tendsto (fun n => hm ((show IsClosed F from hF).apprSeq n))
    exact tendsto_pi_nhds.mpr (fun s => HasOuterApproxClosed.tendsto_lintegral_apprSeq hF (μ s))
  · simpa using hm 1

private theorem strictMono_record_cut (M : Model d) (μ : Measure (Point d)) [IsFiniteMeasure μ]
    (hdom : M.prior ≤ μ) :
    StrictMonoOn (fun a : ℝ => μ.real {x | M.mass x < a}) (Icc 0 1) := by
  intro a ha b hb hab
  let A := {x | M.mass x < a}
  let B := {x | M.mass x < b}
  have hsub : A ⊆ B := fun _ hx => lt_trans hx hab
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have hP {z : ℝ} (hz : z ∈ Icc 0 1) : M.prior.real {x | M.mass x < z} = z := by
    change M.prior.real (M.mass ⁻¹' Iio z) = z
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Iio, M.map_mass,
      measureReal_def, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo, min_eq_left hz.2,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hz.1]
  have hle : M.prior.real (B \ A) ≤ μ.real (B \ A) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hdom _)
  rw [measureReal_sdiff hsub hA, measureReal_sdiff hsub hA, hP ha, hP hb] at hle
  change μ.real A < μ.real B
  linarith

/-- The unit quantile is Borel whenever the records are Borel and dominate the
prior. Strict growth of the sublevel masses gives a measurable inverse test. -/
theorem measurable_record_quantile (M : Model d) {H : ℝ} {ν : ℝ → Measure (Point d)} {q : ℝ → ℝ}
    (hm : Measurable (fun s : Icc 0 H => ν s))
    (hfin : ∀ s ∈ Icc 0 H, IsFiniteMeasure (ν s))
    (hdom : ∀ s ∈ Icc 0 H, M.prior ≤ ν s)
    (hq : ∀ s ∈ Icc 0 H, q s ∈ Icc 0 1)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1) :
    Measurable (fun s : Icc 0 H => q s) := by
  apply measurable_of_Iio
  intro a
  by_cases ha : a ≤ 0
  · have heq : (fun s : Icc 0 H => q s) ⁻¹' Iio a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s
      exact not_lt.mpr (ha.trans (hq _ s.2).1)
    rw [heq]
    exact MeasurableSet.empty
  by_cases hb : 1 < a
  · have heq : (fun s : Icc 0 H => q s) ⁻¹' Iio a = univ :=
      eq_univ_of_forall fun s => (hq _ s.2).2.trans_lt hb
    rw [heq]
    exact MeasurableSet.univ
  let A := {x | M.mass x < a}
  have hA : MeasurableSet A := measurableSet_lt M.measurable_mass measurable_const
  have heq : (fun s : Icc 0 H => q s) ⁻¹' Iio a = {s : Icc 0 H | 1 < (ν s).real A} := by
    ext s
    let := hfin _ s.2
    change q s < a ↔ 1 < (ν s).real A
    rw [← hunit _ s.2]
    exact ((strictMono_record_cut M (ν s) (hdom _ s.2)).lt_iff_lt
      (hq _ s.2) ⟨le_of_not_ge ha, le_of_not_gt hb⟩).symm
  rw [heq]
  exact measurableSet_lt measurable_const ((Measure.measurable_coe hA).comp hm).ennreal_toReal

/-- D1 uniqueness under narrow continuity and the bounded-continuous weak
inflow identity. The unit quantile is specified on the closed time horizon. -/
theorem weakInflow_eq_fluidRecordLaw (M : Model d) {ν : ℝ → Measure (Point d)} {q : ℝ → ℝ}
    {H : ℝ} (hH : 0 ≤ H) (hfin : ∀ s ∈ Icc 0 H, IsFiniteMeasure (ν s))
    (hn : ∀ f : Point d →ᵇ ℝ, Continuous (fun s : Icc 0 H => ∫ x, f x ∂ν s))
    (hdom : ∀ s ∈ Icc 0 H, M.prior ≤ ν s)
    (hmass : ∀ s ∈ Icc 0 H, (ν s).real univ = 1 + s)
    (hq : ∀ s ∈ Icc 0 H, q s ∈ Icc 0 1)
    (hunit : ∀ s ∈ Icc 0 H, (ν s).real {x | M.mass x < q s} = 1)
    (hweak : ∀ t ∈ Icc 0 H, ∀ f : Point d →ᵇ ℝ,
      (∫ x, f x ∂ν t) = (∫ x, f x ∂M.prior) +
        ∫ s in 0..t, ∫ x, cutTest M (q s) (replacementTest M (q s) f) x ∂ν s) :
    ∀ t ∈ Icc 0 H, ν t = fluidRecordLaw M t ∧ q t = r t := by
  have hm := measurable_of_narrow_records ν hfin hn
  have hc := measurable_record_quantile M hm hfin hdom hq hunit
  exact (borelInflow_of_weak M hH hm hc hfin hmass hunit hweak).eq_fluidRecordLaw M hq hunit

/-- For every finite atomless mass marginal dominating the uniform prior, a
unique strict unit-mass quantile exists, including when it equals one. -/
theorem existsUnique_record_quantile (M : Model d) (μ : Measure (Point d)) [IsFiniteMeasure μ]
    [NullSingletonClass (μ.map M.mass)] (hdom : M.prior ≤ μ) :
    ∃! a : Icc (0 : ℝ) 1, μ.real {x | M.mass x < a} = 1 := by
  let η := μ.map M.mass
  let F := fun a : ℝ => μ.real {x | M.mass x < a}
  have hpre (a : ℝ) : M.mass ⁻¹' Ico 0 a = {x | M.mass x < a} := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨measureReal_nonneg, h⟩⟩
  have hF : ContinuousOn F (Icc 0 1) := by
    have hc := intervalIntegral.continuous_primitive (μ := η) (f := fun _ : ℝ => (1 : ℝ))
      (fun a b => intervalIntegrable_const) (0 : ℝ)
    apply hc.continuousOn.congr
    intro a ha
    change F a = ∫ _ in 0..a, (1 : ℝ) ∂η
    rw [intervalIntegral.integral_of_le ha.1, setIntegral_one_eq_measureReal,
      ← measureReal_congr (μ := η) Ico_ae_eq_Ioc]
    change F a = (μ.map M.mass).real (Ico 0 a)
    rw [map_measureReal_apply M.measurable_mass measurableSet_Ico, hpre]
  have h0 : F 0 = 0 := by
    have he : {x | M.mass x < 0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x => not_lt.mpr measureReal_nonneg)
    simp [F, he]
  have h1 : 1 ≤ F 1 := by
    have he : {x | M.mass x < 1} = univ := eq_univ_of_forall M.mass_lt_one
    rw [show F 1 = μ.real univ from congrArg μ.real he]
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top μ univ) (hdom univ)
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hF
    (show 1 ∈ Icc (F 0) (F 1) from ⟨by rw [h0]; norm_num, h1⟩)
  refine ⟨⟨a, ha⟩, heq, ?_⟩
  intro b hb
  exact Subtype.ext ((strictMono_record_cut M μ hdom).injOn b.2 ha (hb.trans heq.symm))

/-- The explicit record measures are narrowly continuous on the full horizon. -/
theorem continuous_integral_fluidRecordLaw (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f : Point d →ᵇ ℝ) : Continuous (fun t : Icc 0 H => ∫ x, f x ∂fluidRecordLaw M t) := by
  have hb x : |f x| ≤ ‖f‖ := f.norm_coe_le_norm x
  have hi := intervalIntegrable_fluidInflow M hH f.continuous.measurable hb
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hH] at hc
  have heq (t : Icc 0 H) : (∫ x, f x ∂fluidRecordLaw M t) = (∫ x, f x ∂M.prior) +
      ∫ s in 0..(t:ℝ), fluidLiveMean M s (replacementTest M (r s) f) := by
    rw [integral_fluidRecordLaw, fluidRecordMean_eq_prior_add_inflow M t.2.1 f.continuous.measurable hb]
  simp only [heq]
  exact continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hc)

/-- At nonnegative times the explicit records retain at least the prior mass
on every measurable set. -/
theorem prior_le_fluidRecordLaw (M : Model d) {t : ℝ} (ht : 0 ≤ t) :
    M.prior ≤ fluidRecordLaw M t := by
  have hweight (x : Point d) : 1 ≤ recordDensity M t x := by
    unfold recordDensity
    split_ifs with h
    · exact le_min (Real.one_le_exp_iff.mpr ht) ((one_le_inv₀ h).mpr (M.mass_lt_one _).le)
    · exact Real.one_le_exp_iff.mpr ht
  calc
    M.prior = M.prior.withDensity (fun _ => 1) := by simp
    _ ≤ _ := withDensity_mono (ae_of_all _ fun x =>
      show (1 : ℝ≥0∞) ≤ ((recordDensity M t x).toNNReal : ℝ≥0∞) from by
        exact_mod_cast (show (1 : ℝ≥0) ≤ (recordDensity M t x).toNNReal from
          by simpa using Real.toNNReal_mono (hweight x)))

/-- Every explicit record has atomless mass marginal. -/
theorem nullSingleton_fluidRecordLaw_mass (M : Model d) (t : ℝ) :
    NullSingletonClass ((fluidRecordLaw M t).map M.mass) := by
  constructor
  intro a
  rw [Measure.map_apply M.measurable_mass (measurableSet_singleton a)]
  apply (withDensity_absolutelyContinuous M.prior _)
  rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton a), M.map_mass]
  exact measure_singleton a

/-- The weak inflow starts from the original prior. -/
theorem fluidRecordLaw_zero (M : Model d) : fluidRecordLaw M 0 = M.prior := by
  symm
  apply Measure.eq_of_le_of_measure_univ_eq (prior_le_fluidRecordLaw M le_rfl)
  have hm := (borelInflow_fluidRecordLaw M 0).1.mass 0 ⟨le_rfl, le_rfl⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change M.prior.real univ = (fluidRecordLaw M 0).real univ
  simp [hm]

/-- The explicit record satisfies D1 (5) in precisely the test formulation
used by the uniqueness theorem, including every signed bounded continuous test. -/
theorem fluidRecordLaw_weakEquation (M : Model d) {t : ℝ} (ht : 0 ≤ t)
    (f : Point d →ᵇ ℝ) :
    (∫ x, f x ∂fluidRecordLaw M t) = (∫ x, f x ∂M.prior) +
      ∫ s in 0..t, ∫ x, cutTest M (r s) (replacementTest M (r s) f) x ∂fluidRecordLaw M s := by
  simp only [integral_fluidRecordLaw, fluidRecordMean_cutTest]
  exact fluidRecordMean_eq_prior_add_inflow M ht f.continuous.measurable
    (C := ‖f‖) (fun x => f.norm_coe_le_norm x)

end NestedSampling
