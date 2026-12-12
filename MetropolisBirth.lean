module

public import ConditionalBirth
public import MassGeometry
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.CondDistrib

/-! # The Metropolis kernel in the conditional birth law -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace NestedSampling
variable {d : ℕ}

/-- The one-attempt transition at a fixed likelihood threshold, including rejection. -/
def metropolisKernel (D : SamplerData d) (level : ℝ) : Kernel (Point d) (Point d) where
  toFun x := (D.proposal.prod unitDraw).map (attempt D level x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h (x : Point d) : Measurable (attempt D level x) :=
      measurable_attempt D measurable_const measurable_const measurable_id
    simp_rw [Measure.map_apply (h _) hA]
    exact measurable_measure_prodMk_left
      ((measurable_attempt D measurable_const measurable_fst measurable_snd) hA)

instance (D : SamplerData d) (level : ℝ) : IsMarkovKernel (metropolisKernel D level) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure ((D.proposal.prod unitDraw).map (attempt D level x))
    infer_instance

/-- A chain at a zero-density seed stays at that position. -/
theorem metropolisKernel_of_density_zero (D : SamplerData d) (level : ℝ) (x : Point d)
    (hx : D.p x = 0) : metropolisKernel D level x = Measure.dirac x := by
  change (D.proposal.prod unitDraw).map (attempt D level x) = _
  have h : attempt D level x = fun _ => x := by funext e; simp [attempt, hx]
  rw [h, Measure.map_const, measure_univ, one_smul]

theorem metropolisKernel_pow_of_density_zero (D : SamplerData d) (level : ℝ) (x : Point d)
    (hx : D.p x = 0) (m : ℕ) : (metropolisKernel D level ^ m) x = Measure.dirac x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ]
    change ((metropolisKernel D level ^ m) ∘ₖ metropolisKernel D level) x = _
    rw [Kernel.comp_apply, metropolisKernel_of_density_zero D level x hx,
      Measure.dirac_bind (metropolisKernel D level ^ m).measurable, ih]

def acceptanceProbability (D : SamplerData d) (level : ℝ) (x y : Point d) : ℝ :=
  if level < D.likelihood y ∧ 0 < D.p x then min 1 (D.p y / D.p x) else 0

private theorem integrate_acceptance_uniform (D : SamplerData d) (level : ℝ)
    (x e : Point d) (f : Point d → ℝ) :
    (∫ u, f (attempt D level x (e,u)) ∂unitDraw) =
      acceptanceProbability D level x (x+e) * f (x+e) +
        (1 - acceptanceProbability D level x (x+e)) * f x := by
  classical
  by_cases h : level < D.likelihood (x+e) ∧ 0 < D.p x
  · let b := D.p (x+e) / D.p x
    have hb : 0 ≤ b := div_nonneg (D.p_nonneg _) h.2.le
    have hm : unitDraw.real (Set.Iio b) = min 1 b := by
      simp [unitDraw, measureReal_restrict_apply, Set.Iio_inter_Ioo, min_comm b,
        Real.volume_real_Ioo, le_min (by norm_num : (0:ℝ) ≤ 1) hb]
    have hc : unitDraw.real (Set.Iio b)ᶜ = 1 - min 1 b := by
      have he := measureReal_add_measureReal_compl (μ := unitDraw) (measurableSet_Iio (a := b))
      rw [hm, probReal_univ] at he
      linarith
    have heq : (fun u => f (attempt D level x (e,u))) =
        (Set.Iio b).piecewise (fun _ => f (x+e)) (fun _ => f x) := by
      funext u
      simp [attempt, h.1, h.2, Set.piecewise, b, lt_div_iff₀ h.2, apply_ite f]
    rw [heq, integral_piecewise measurableSet_Iio integrableOn_const integrableOn_const]
    simp only [setIntegral_const, hm, hc, smul_eq_mul, acceptanceProbability, ite_eq_left h]
    rfl
  · have heq : (fun u => f (attempt D level x (e,u))) = fun _ => f x := by
      funext u
      exact congrArg f (ite_eq_right (fun ha => h ⟨ha.1, ha.2.1⟩))
    simp [heq, acceptanceProbability, h]

/-- Integral form of the accepted-proposal term plus the rejection atom.
Taking indicators gives the kernel on every measurable set. -/
theorem integral_metropolisKernel (D : SamplerData d) (level : ℝ) (x : Point d)
    (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ y, f y ∂metropolisKernel D level x) =
      ∫ e, acceptanceProbability D level x (x+e) * f (x+e) +
        (1 - acceptanceProbability D level x (x+e)) * f x ∂D.proposal := by
  have h : Measurable (attempt D level x) :=
    measurable_attempt D measurable_const measurable_const measurable_id
  change (∫ y, f y ∂(D.proposal.prod unitDraw).map (attempt D level x)) = _
  rw [integral_map h.aemeasurable hf.aestronglyMeasurable,
    integral_prod (fun e => f (attempt D level x e)) (.of_bound (hf.comp h).aestronglyMeasurable
      C (ae_of_all _ fun e => hb _))]
  exact integral_congr_ae (ae_of_all _ fun e => integrate_acceptance_uniform D level x e f)

/-- At event `k+1`, take `z` to be the deleted position. Under likelihood–mass order
reversal, one attempt from any current state `x` uses the strict mass cutoff `M.mass z`.
A proposal tied with `z` contributes the rejection value `f x`. -/
theorem integral_metropolisKernel_eq_attemptTest (M : Model d)
    (reverseOrder : ∀ x y, M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x)
    (z x : Point d) (f : Point d → ℝ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) :
    (∫ y, f y ∂metropolisKernel M.toSamplerData (M.likelihood z) x) =
      attemptTest M (M.mass z) f x := by
  rw [integral_metropolisKernel M.toSamplerData (M.likelihood z) x f hf hb]
  simp only [attemptTest, Model.proposal, acceptanceProbability, Model.toSamplerData, reverseOrder,
    M.p_pos, and_true, true_and]

/-- The one-attempt kernel on a Borel set, in the manuscript's proposed-position coordinates. -/
theorem metropolisKernel_real_apply (D : SamplerData d) (level : ℝ) (x : Point d)
    (A : Set (Point d)) (hA : MeasurableSet A) :
    (metropolisKernel D level x).real A =
      (∫ y in A, acceptanceProbability D level x y ∂multivariateGaussian x D.S) +
      A.indicator (fun _ => (1 : ℝ)) x *
        (1 - ∫ y, acceptanceProbability D level x y ∂multivariateGaussian x D.S) := by
  classical
  let α := acceptanceProbability D level x
  let f := A.indicator (fun _ => (1 : ℝ))
  let Q := multivariateGaussian x D.S
  have hα : Measurable α := by
    unfold α acceptanceProbability
    apply Measurable.ite ((measurableSet_lt measurable_const D.likelihood_measurable).inter
      (MeasurableSet.const _))
    · exact measurable_const.min (D.p_measurable.div_const _)
    · exact measurable_const
  have hαInt : Integrable α Q := by
    apply Integrable.of_bound hα.aestronglyMeasurable 1
    exact ae_of_all _ fun y => by
      dsimp [α, acceptanceProbability]
      split_ifs with h
      · rw [abs_of_nonneg (le_min zero_le_one
          (div_nonneg (D.p_nonneg _) h.2.le))]
        exact min_le_left _ _
      · simp
  have hf : Measurable f := measurable_const.indicator hA
  have hfBound (y) : |f y| ≤ 1 := by by_cases hy : y ∈ A <;> simp [f, hy]
  have hshift : D.proposal.map (fun e => x + e) = Q := by
    simp only [SamplerData.proposal, Q, multivariateGaussian, zero_add]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  let g := fun y => A.indicator α y + (1 - α y) * f x
  have hg : Measurable g := (hα.indicator hA).add ((measurable_const.sub hα).mul_const _)
  have hsplit (y) : α y * f y + (1 - α y) * f x = g y := by
    by_cases hy : y ∈ A <;> simp [g, f, hy]
  calc
    _ = ∫ y, f y ∂metropolisKernel D level x := by simp [f, integral_indicator_const _ hA]
    _ = ∫ e, g (x + e) ∂D.proposal := by
      rw [integral_metropolisKernel D level x f hf hfBound]
      exact integral_congr_ae (ae_of_all _ fun e => hsplit (x+e))
    _ = ∫ y, g y ∂Q := by
      rw [← hshift, integral_map (by fun_prop) hg.aestronglyMeasurable]
    _ = _ := by
      rw [show (∫ y, g y ∂Q) = _ from integral_add (hαInt.indicator hA)
        (((integrable_const _).sub hαInt).mul_const (f x)), integral_indicator hA,
        integral_mul_const, integral_sub (integrable_const _) hαInt]
      simp [Q, α, f, mul_comm]

theorem kernelPower_markov {E : Type*} [MeasurableSpace E] (K : Kernel E E)
    [IsMarkovKernel K] (m : ℕ) : IsMarkovKernel (K ^ m) := by
  induction m with
  | zero => change IsMarkovKernel (Kernel.id : Kernel E E); infer_instance
  | succ m ih =>
    rw [pow_succ]
    change IsMarkovKernel ((K ^ m) ∘ₖ K)
    infer_instance

/-- Integrating independent attempts gives exactly the composition power of the one-attempt
kernel. The number of attempts can include zero in this induction. -/
private theorem integral_walk_pow (D : SamplerData d) (level : ℝ) (m : ℕ)
    (x : Point d) (f : Point d → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ w : Fin m → Point d × ℝ, f ((List.finRange m).foldl
      (fun z j => attempt D level z (w j)) x)
      ∂(Measure.pi fun _ : Fin m => D.proposal.prod unitDraw)) =
      ∫ y, f y ∂(metropolisKernel D level ^ m) x := by
  let K := metropolisKernel D level
  let Q := D.proposal.prod unitDraw
  induction m generalizing x with
  | zero =>
    simp only [List.finRange_zero, List.foldl_nil, integral_const, probReal_univ, one_smul, pow_zero]
    exact (integral_dirac f x).symm
  | succ m ih =>
    let u := fun p : (Point d × ℝ) × (Fin m → Point d × ℝ) =>
      f ((List.finRange m).foldl (fun z j => attempt D level z (p.2 j)) (attempt D level x p.1))
    have hu : Measurable u := hf.comp (measurable_walk D measurable_const measurable_snd _
      (measurable_attempt D measurable_const measurable_const measurable_fst))
    have huInt : Integrable u (Q.prod (Measure.pi fun _ : Fin m => Q)) :=
      .of_bound hu.aestronglyMeasurable C (ae_of_all _ fun z => hb _)
    have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => Q) 0).integral_comp' u
    have hfirst : (∫ w : Fin (m+1) → Point d × ℝ, f ((List.finRange (m+1)).foldl
        (fun z j => attempt D level z (w j)) x) ∂Measure.pi (fun _ => Q)) =
        ∫ p, u p ∂Q.prod (Measure.pi fun _ : Fin m => Q) := by
      simpa only [List.finRange_succ, List.foldl_cons, List.foldl_map, u,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
        Fin.removeNth, Fin.succAbove_zero] using hsplit
    let _ := kernelPower_markov K m
    have hnext : Integrable f (((K ^ m) ∘ₖ K) x) :=
      .of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
    have hmean : Measurable (fun z => ∫ y, f y ∂(K ^ m) z) :=
      hf.stronglyMeasurable.integral_kernel.measurable
    rw [hfirst, integral_prod _ huInt, pow_succ]
    change (∫ e, ∫ w : Fin m → Point d × ℝ, f ((List.finRange m).foldl
      (fun z j => attempt D level z (w j)) (attempt D level x e)) ∂Measure.pi (fun _ => Q) ∂Q) =
      ∫ y, f y ∂((K ^ m) ∘ₖ K) x
    calc
      _ = ∫ e, (∫ y, f y ∂(K ^ m) (attempt D level x e)) ∂Q :=
        integral_congr_ae (ae_of_all _ fun e => ih (attempt D level x e))
      _ = ∫ z, (∫ y, f y ∂(K ^ m) z) ∂K x := by
        change _ = ∫ z, (∫ y, f y ∂(K ^ m) z) ∂Q.map (attempt D level x)
        exact (integral_map
          (measurable_attempt D measurable_const measurable_const measurable_id).aemeasurable
          hmean.aestronglyMeasurable).symm
      _ = _ := (Kernel.integral_comp hnext).symm

theorem walkTest_eq_kernelPower (D : SamplerData d) (level : ℝ) (f : Point d → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) (x : Point d) :
    walkTest D level f x = ∫ y, f y ∂(metropolisKernel D level ^ D.T) x :=
  integral_walk_pow D level D.T x f hf hb

/-- With the deleted position fixed, the physical kernel power acts on tests by iterating
the mass-coordinate attempt operator once per attempt. -/
theorem integral_metropolisKernel_pow_eq_iterate_attemptTest (M : Model d)
    (reverseOrder : ∀ x y, M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x)
    (z : Point d) (m : ℕ) (f : Point d → ℝ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) (x : Point d) :
    (∫ y, f y ∂(metropolisKernel M.toSamplerData (M.likelihood z) ^ m) x) =
      ((attemptTest M (M.mass z))^[m] f) x := by
  let K := metropolisKernel M.toSamplerData (M.likelihood z)
  change (∫ y, f y ∂(K ^ m) x) = _
  induction m generalizing x with
  | zero => exact integral_dirac f x
  | succ m ih =>
    let _ := kernelPower_markov K m
    let g := fun u => ∫ y, f y ∂(K ^ m) u
    have hg : Measurable g := hf.stronglyMeasurable.integral_kernel.measurable
    have hgBound (u) : |g u| ≤ C := by
      simpa [g, Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (μ := (K ^ m) u) (f := f) (ae_of_all _ hb))
    have hint : Integrable f (((K ^ m) ∘ₖ K) x) :=
      .of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
    rw [pow_succ, Function.iterate_succ_apply']
    calc
      _ = ∫ u, g u ∂K x := Kernel.integral_comp hint
      _ = attemptTest M (M.mass z) g x :=
        integral_metropolisKernel_eq_attemptTest M reverseOrder z x g hg hgBound
      _ = _ := by rw [show g = (attemptTest M (M.mass z))^[m] f from funext ih]

/-- The physical walk from a given seed uses the deleted position's mass cutoff for all
`M.T` attempts, including rejected attempts. -/
theorem walkTest_eq_replacementTest (M : Model d)
    (reverseOrder : ∀ x y, M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x)
    (z : Point d) (f : Point d → ℝ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) (x : Point d) :
    walkTest M.toSamplerData (M.likelihood z) f x = replacementTest M (M.mass z) f x := by
  rw [walkTest_eq_kernelPower M.toSamplerData _ f hf hb]
  exact integral_metropolisKernel_pow_eq_iterate_attemptTest M reverseOrder z M.T f hf hb x

/-- At event `k+1`, the deletion-history prediction is the average of the mass-coordinate
replacement test over the surviving labels. -/
theorem massBirthLaw_of_reverseOrder (M : Model d)
    (reverseOrder : ∀ x y, M.likelihood x < M.likelihood y ↔ M.mass y < M.mass x) :
    ProofPlan.MassBirthLaw M := by
  intro n k f hf ⟨C, hb⟩
  simp only [← walkTest_eq_replacementTest M reverseOrder _ f hf hb]
  exact borelBirthLaw M.toSamplerData n k f hf ⟨C, hb⟩

/-- The conditional birth law in mass coordinates for every smooth model. -/
theorem massBirthLaw (M : Model d) : ProofPlan.MassBirthLaw M :=
  massBirthLaw_of_reverseOrder M M.likelihood_lt_iff_mass_lt

/-- Manuscript conditional birth law with the full T-step Metropolis kernel. -/
theorem condExp_birth_kernelPower (D : SamplerData d) (n k : ℕ) (f : Point d → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (runLaw D n)[fun ω => f (birth D n ω (k+1)) |
      MeasurableSpace.comap (ProofPlan.deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω =>
        let X := live D n ω k
        let i := victim D X (ω.2 k).1
        (∑ a : Fin (n+1), ∫ y, f y ∂(metropolisKernel D (D.likelihood (X i)) ^ D.T)
          (X (i.succAbove a))) / (n+1 : ℝ) := by
  simpa only [survivorBirthMean, walkTest_eq_kernelPower D _ f hf hb] using
    condExp_birth D n k f hf ⟨C, hb⟩

/-- Conditional probability of a measurable birth event, on the probability scale. -/
theorem condProb_birth_mem (D : SamplerData d) (n k : ℕ) (A : Set (Point d))
    (hA : MeasurableSet A) :
    (runLaw D n)[fun ω => A.indicator (fun _ => (1 : ℝ)) (birth D n ω (k+1)) |
      MeasurableSpace.comap (ProofPlan.deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω =>
        let X := live D n ω k
        let i := victim D X (ω.2 k).1
        (∑ a : Fin (n+1), ((metropolisKernel D (D.likelihood (X i)) ^ D.T)
          (X (i.succAbove a))).real A) / (n+1 : ℝ) := by
  classical
  have hb (x : Point d) : |A.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [hx]
  simpa only [integral_indicator_const _ hA, smul_eq_mul, mul_one] using
    condExp_birth_kernelPower D n k _ (measurable_const.indicator hA) hb

private theorem ae_eq_measures_of_forall_set {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [StandardBorelSpace E] {μ : Measure Ω} (P Q : Ω → Measure E)
    [∀ ω, IsFiniteMeasure (P ω)]
    (h : ∀ A, MeasurableSet A → ∀ᵐ ω ∂μ, P ω A = Q ω A) : P =ᵐ[μ] Q := by
  -- Rational half-lines determine the measures after a Borel embedding into ℝ.
  let e := embeddingReal E
  have he := measurableEmbedding_embeddingReal E
  have hrat (q : ℚ) := h (e ⁻¹' Set.Iic (q : ℝ)) (he.measurable measurableSet_Iic)
  filter_upwards [ae_all_iff.mpr hrat, h Set.univ .univ] with ω hω huniv
  apply he.map_injective
  apply ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat
  · intro A hA
    obtain ⟨q, rfl⟩ : ∃ q : ℚ, Set.Iic (q : ℝ) = A := by simpa using hA
    simpa only [Measure.map_apply he.measurable measurableSet_Iic] using hω q
  · simpa only [Measure.map_apply he.measurable .univ, Set.preimage_univ] using huniv

/-- The regular conditional law of the newborn, with a single exceptional null set for the
equality of measures. Each surviving label contributes one T-step transition measure. -/
theorem condDistrib_birth (D : SamplerData d) (n k : ℕ) :
    (fun ω => condDistrib (fun ξ => birth D n ξ (k+1)) (ProofPlan.deletionHistory D n k)
      (runLaw D n) (ProofPlan.deletionHistory D n k ω)) =ᵐ[runLaw D n]
      fun ω =>
        let X := live D n ω k
        let i := victim D X (ω.2 k).1
        (n+1 : ℝ≥0)⁻¹ • ∑ a : Fin (n+1),
          (metropolisKernel D (D.likelihood (X i)) ^ D.T) (X (i.succAbove a)) := by
  classical
  have hp : Measurable (ProofPlan.deletionHistory D n k) := by
    unfold ProofPlan.deletionHistory
    fun_prop
  let Y := fun ω => birth D n ω (k+1)
  apply ae_eq_measures_of_forall_set
  intro A hA
  have hcond := condDistrib_ae_eq_condExp (μ := runLaw D n) hp (measurable_birth D n (k+1)) hA
  have hind : (Y ⁻¹' A).indicator (1 : Noise D n → ℝ) =
      fun ω => A.indicator (fun _ => (1 : ℝ)) (Y ω) := by
    ext ω
    by_cases h : Y ω ∈ A <;> simp [Set.indicator, h]
  change (fun ω => _) =ᵐ[runLaw D n]
    (runLaw D n)[(Y ⁻¹' A).indicator (1 : Noise D n → ℝ) |
      MeasurableSpace.comap (ProofPlan.deletionHistory D n k) inferInstance] at hcond
  rw [hind] at hcond
  filter_upwards [hcond.trans (condProb_birth_mem D n k A hA)] with ω heq
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let K := metropolisKernel D (D.likelihood (X i)) ^ D.T
  let _ : IsMarkovKernel K := kernelPower_markov _ _
  change _ = ((n+1 : ℝ≥0)⁻¹ • ∑ a : Fin (n+1), K (X (i.succAbove a))) A
  rw [← measureReal_eq_measureReal_iff, measureReal_nnreal_smul_apply,
    measureReal_def (μ := ∑ a : Fin (n+1), K (X (i.succAbove a))),
    Measure.finsetSum_apply, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simpa only [div_eq_inv_mul, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
    measureReal_def] using heq

end NestedSampling
