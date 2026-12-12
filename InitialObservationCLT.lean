module

public import InitialVectorCLT
public import InitialCompanions
import StoppingMeasurability
import BackwardSeries
import Mathlib.Probability.ProductMeasure

/-! # Joint fluctuations of the actual observations at the initial event -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

/-- Transfer convergence through a negligible perturbation on varying row spaces. -/
theorem tendstoInDistribution_of_row_perturbation
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {A : Type*} [MeasurableSpace A] {Q : Measure A}
    [IsProbabilityMeasure Q] {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X Y : (n : ℕ) → Ω n → E} {Z : A → E}
    (hX : TendstoInDistribution X atTop Z P Q) (hm : ∀ n, Measurable (Y n))
    (hXm : ∀ n, Measurable (X n))
    (he : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε ≤ ‖Y n ω - X n ω‖}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z P Q := by
  let μ := Measure.infinitePi P
  let e (n : ℕ) (ω : ∀ n, Ω n) := ω n
  have hp n : MeasurePreserving (e n) μ (P n) := measurePreserving_eval_infinitePi P n
  have hid (W : (n : ℕ) → Ω n → E) (hw : ∀ n, Measurable (W n)) (n : ℕ) :
      μ.map (W n ∘ e n) = (P n).map (W n) := by
    rw [← Measure.map_map (hw n) (hp n).measurable, (hp n).map_eq]
  have hx' : TendstoInDistribution (fun n => X n ∘ e n) atTop Z (fun _ => μ) Q := by
    refine ⟨fun n => ((hXm n).comp (hp n).measurable).aemeasurable, hX.aemeasurable_limit, ?_⟩
    exact hX.tendsto.congr fun n => Subtype.ext (hid X hXm n).symm
  have he' : TendstoInMeasure μ ((fun n => Y n ∘ e n) - (fun n => X n ∘ e n)) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    apply (he ε hε).congr
    intro n
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, Function.comp_apply, Set.preimage_ofPred_eq] using
      ((hp n).measure_preimage (measurableSet_le measurable_const
        (((hm n).sub (hXm n)).norm)).nullMeasurableSet).symm
  have hy' := tendstoInDistribution_of_tendstoInMeasure_sub (fun n => Y n ∘ e n) Z hx' he'
    (fun n => ((hm n).comp (hp n).measurable).aemeasurable)
  exact ⟨fun n => (hm n).aemeasurable, hX.aemeasurable_limit,
    hy'.tendsto.congr fun n => Subtype.ext (hid Y hm n)⟩

/-- Admissible record tests are bounded Borel functions even when a word contains cuts. -/
theorem Tests.record_measurable_bounded {M : Model d} (F : Tests M m l) (i : Fin m) :
    Measurable (F.record i) ∧ ∃ C : ℝ, ∀ x, |F.record i x| ≤ C := by
  let B (f : Point d → ℝ) := Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C
  have hcut (a : ℝ) {g : Point d → ℝ} (hg : B g) : B (cutTest M a g) := by
    obtain ⟨hm, C, hC⟩ := hg
    refine ⟨Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hm measurable_const,
      C, fun x => ?_⟩
    unfold cutTest
    split_ifs
    · exact hC x
    · simpa using (abs_nonneg (g x)).trans (hC x)
  have hw (j : Fin l) (w : List WordOp) : B (wordTest M (F.base j) w) := by
    induction w with
    | nil => exact ⟨(F.continuous_base j).measurable, F.bounded_base j⟩
    | cons a w ih =>
      cases a with
      | cut a => exact hcut a ih
      | inflow a =>
        obtain ⟨hm, C, hC⟩ := ih
        exact hcut a ⟨measurable_iterate_attemptTest M a M.T hm, C,
          abs_iterate_attemptTest_le M a M.T hC⟩
  change B (F.record i)
  refine Submodule.span_induction (p := fun f _ => B f) ?_ ?_ ?_ ?_ (F.record_span i)
  · rintro _ ⟨j, w, rfl⟩
    exact hw j w
  · exact ⟨measurable_const, 0, fun _ => by simp⟩
  · intro f g _ _ hf hg
    obtain ⟨hm, C, hC⟩ := hf
    obtain ⟨hn, D, hD⟩ := hg
    exact ⟨hm.add hn, C+D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  · intro c f _ hf
    obtain ⟨hm, C, hC⟩ := hf
    exact ⟨hm.const_mul c, |c| * C, fun x => by
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

/-- The prior test for each coordinate of the initial Gaussian vector.
Both cutoff and clock pairs have zero Gaussian fluctuations. -/
def initialObservationTest (M : Model d) (F : Tests M m l) : Coord m l → Point d → ℝ
  | .record i => F.record i
  | .cut i | .live i => F.base i
  | .evidence => M.likelihood
  | .current | .revealed | .currentClock | .revealedClock => fun _ => 0

private theorem initialObservationTest_regular (M : Model d) (F : Tests M m l) (c : Coord m l) :
    Measurable (initialObservationTest M F c) ∧
      ∃ C : ℝ, ∀ x, |initialObservationTest M F c x| ≤ C := by
  cases c with
  | record i => exact F.record_measurable_bounded i
  | cut i | live i => exact ⟨(F.continuous_base i).measurable, F.bounded_base i⟩
  | evidence =>
    rw [initialObservationTest, ← F.likelihood_eq]
    exact ⟨(F.continuous_base _).measurable, F.bounded_base _⟩
  | _ => exact ⟨measurable_const, 0, fun _ => by simp [initialObservationTest]⟩

theorem initialObservationTest_memLp (M : Model d) (F : Tests M m l) (c : Coord m l) :
    MemLp (initialObservationTest M F c) 2 M.prior := by
  obtain ⟨hm, B, hB⟩ := initialObservationTest_regular M F c
  exact MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)

private theorem fluidRecordMean_zero_prior (M : Model d) (f : Point d → ℝ) :
    fluidRecordMean M 0 f = ∫ x, f x ∂M.prior := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : 0 < M.mass x
  · simp [h, min_eq_left ((one_le_inv₀ h).2 (M.mass_lt_one x).le)]
  · simp [h]

def initialObservationError (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Coord m l → ℝ
  | .current => Real.sqrt (population n) * (currentMass M n ω 0 - 1)
  | .currentClock => Real.sqrt (population n) * (-Real.log (currentMass M n ω 0))
  | _ => 0

theorem initial_observation_decomposition (M : Model d) (F : Tests M m l)
    (n : ℕ) (ω : Noise M.toSamplerData n) (c : Coord m l) :
    fluctuation M F n ω 0 c =
      (initialFluctuationVector M.toSamplerData (initialObservationTest M F) n ω) c +
      initialObservationError M n ω c := by
  cases c <;> simp [fluctuation, observation, centre, initialObservationError, initialObservationTest,
    initialFluctuationVector, recordAt, recordMean, completed, total_zero, Model.evidence,
    revealedMass, r, fluidRecordMean_zero_prior, fluidLiveMean, cutTest, M.mass_lt_one, liveMean]
  exact Or.inl rfl

/-- The complete vector of event-zero observations converges under the actual
row laws, with the same Gaussian driving the cut, live and evidence coordinates. -/
theorem initial_observation_clt (M : Model d) (F : Tests M m l) :
    TendstoInDistribution (fun n ω => fluctuation M F n ω 0) atTop WithLp.ofLp
      (runLaw M.toSamplerData)
      (multivariateGaussian 0 (initialTestCov M.toSamplerData (initialObservationTest M F))) := by
  let g := initialObservationTest M F
  let X (n : ℕ) (ω : Noise M.toSamplerData n) :=
    (initialFluctuationVector M.toSamplerData g n ω).ofLp
  have hm c : Measurable (g c) := (initialObservationTest_regular M F c).1
  have hX := (initial_liveMean_vector_clt M.toSamplerData hm (initialObservationTest_memLp M F)).continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Coord m l => ℝ))
  have hXm (n : ℕ) : Measurable (X n) := by
    apply Measurable.of_eval
    intro c
    exact ((measurable_liveMean _ n 0 (hm c)).sub_const _).const_mul _
  refine tendstoInDistribution_of_row_perturbation (X := X) hX ?_ hXm ?_
  · intro n
    apply Measurable.of_eval
    intro c
    simp_rw [initial_observation_decomposition]
    apply ((hXm n).eval (a := c)).add
    cases c <;> first | exact measurable_const
                      | exact ((measurable_currentMass_zero M n).sub_const _).const_mul _
                      | exact (measurable_currentMass_zero M n).log.neg.const_mul _
  · intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (initial_cutoff_clock_negligible M hε) (fun _ => bot_le)
    intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    contrapose! hω
    apply (pi_norm_lt_iff hε).2
    intro c
    change |fluctuation M F n ω 0 c - (initialFluctuationVector M.toSamplerData g n ω) c| < ε
    rw [initial_observation_decomposition]
    change |(_ + initialObservationError M n ω c) - _| < ε
    rw [add_sub_cancel_left]
    cases c <;> first | exact hω.1 | exact hω.2 | simpa [initialObservationError] using hε

/-- The covariance of the event-zero Gaussian is exactly the zero-time
block of the joint covariance prescribed in the challenge. -/
theorem initial_observation_cov_eq_limitCov (M : Model d) (F : Tests M m l)
    (c c' : Coord m l) :
    initialTestCov M.toSamplerData (initialObservationTest M F) c c' = limitCov M F 0 c 0 c' := by
  rw [initialTestCov, covariance_eq_sub (initialObservationTest_memLp M F c)
    (initialObservationTest_memLp M F c')]
  have hxi (f g : Point d → ℝ) :
      xiCov M 0 f 0 g = testCov (fun h => ∫ x, h x ∂M.prior) f g := by
    simp [xiCov, backward_eq_of_le M le_rfl]
  cases c <;> cases c' <;>
    simp [initialObservationTest, limitCov, projectField, liveProjection, r, cutTest,
      M.mass_lt_one, hxi, testCov]

end NestedSampling
