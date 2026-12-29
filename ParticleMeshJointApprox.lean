module

public import ParticleMeshJointRemainder

/-! # Checking the mesh approximation in probability

Once the marginal transform is known, only probability bounds for the
distance to the fixed-prefix test are needed for the joint transform.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {H : ℝ}

theorem MeshTest.marginal (T : MeshTest M.toSamplerData H) (hH : 0 ≤ H) :
    Tendsto (fun n => (∫ ω, T.value n (completed n H) ω ∂runLaw M.toSamplerData n) -
      T.centre n) atTop (𝓝 0) := by
  simpa using T.evidence hH 0

theorem mesh_bounded_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Ω → ℂ} (ha : Measurable A) (hb : Measurable B)
    (ba : ∀ ω, ‖A ω‖ ≤ 1) (bb : ∀ ω, ‖B ω‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, ‖A ω - B ω‖ ∂μ) ≤ ε + 2 * μ.real {ω | ε ≤ ‖A ω - B ω‖} := by
  let E := {ω | ε ≤ ‖A ω - B ω‖}
  have hm : MeasurableSet E := measurableSet_le measurable_const (ha.sub hb).norm
  have hi : Integrable A μ := .of_bound ha.aestronglyMeasurable 1 (ae_of_all _ ba)
  have hj : Integrable B μ := .of_bound hb.aestronglyMeasurable 1 (ae_of_all _ bb)
  have ht := (integrable_const (μ := μ) (2 : ℝ)).indicator hm
  calc
    _ ≤ ∫ ω, ε + E.indicator (fun _ => (2:ℝ)) ω ∂μ := by
      refine integral_mono (hi.sub hj).norm ((integrable_const _).add ht) ?_
      intro ω
      change ‖A ω - B ω‖ ≤ ε + E.indicator (fun _ => (2:ℝ)) ω
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h]
        exact (norm_sub_le ..).trans (by linarith [ba ω,bb ω])
      · rw [Set.indicator_of_notMem h, add_zero]
        exact (lt_of_not_ge h).le
    _ = _ := by
      rw [integral_add (integrable_const _) ht, integral_const, probReal_univ, one_smul,
        integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]

/-- The approximation in probability need only hold in the successive
large-prefix and large-population limit. -/
theorem meshApprox_of_probability
    (T : ∀ j : ℕ, MeshTest M.toSamplerData j) {A : ∀ n, Noise M.toSamplerData n → ℂ}
    (ha : ∀ n, Measurable (A n)) (ba : ∀ n ω, ‖A n ω‖ ≤ 1) {a : ℂ}
    (hmarg : Tendsto (fun n => ∫ ω, A n ω ∂runLaw M.toSamplerData n) atTop (𝓝 a))
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
      (runLaw M.toSamplerData n).real
        {ω | ε ≤ ‖A n ω - (T j).value n (completed n j) ω‖} ≤ ε) :
    MeshApprox M T A a := by
  intro ε hε
  have he : 0 < ε/8 := by positivity
  filter_upwards [hp _ he] with j hj
  have h := tendsto_zero_iff_norm_tendsto_zero.mp ((T j).marginal (Nat.cast_nonneg _))
  filter_upwards [hj, h.eventually_lt_const he, (tendsto_iff_norm_sub_tendsto_zero.mp hmarg).eventually_lt_const he]
    with n hn h₁ h₂
  let μ := runLaw M.toSamplerData n
  let B := (T j).value n (completed n j)
  have hb : Measurable B :=
    ((T j).adapted n _).mono ((completedFiltration M.toSamplerData n).le _) le_rfl
  have bb : ∀ ω, ‖B ω‖ ≤ 1 := (T j).bound n _
  have hi : Integrable (A n) μ := .of_bound (ha n).aestronglyMeasurable 1 (ae_of_all _ (ba n))
  have hk : Integrable B μ := .of_bound hb.aestronglyMeasurable 1 (ae_of_all _ bb)
  let x := ∫ ω, A n ω ∂μ
  let y := ∫ ω, B ω ∂μ
  let r := ∫ ω, ‖A n ω - B ω‖ ∂μ
  have hr : r ≤ ε/8 + 2 * (ε/8) :=
    (mesh_bounded_L1 (ha n) hb (ba n) bb he).trans (by gcongr)
  have hxy : ‖x - y‖ ≤ r := by
    unfold x y
    rw [← integral_sub hi hk]
    exact norm_integral_le_integral_norm _
  change ‖x - a‖ < ε/8 at h₂
  change ‖y - (T j).centre n‖ < ε/8 at h₁
  change r + ‖a - (T j).centre n‖ ≤ ε
  rw [norm_sub_rev] at h₂
  linarith only [hr,hxy,h₁,h₂,norm_sub_le_norm_sub_add_norm_sub a x ((T j).centre n),
    norm_sub_le_norm_sub_add_norm_sub x y ((T j).centre n)]

end ParticleReview.Shrinking
