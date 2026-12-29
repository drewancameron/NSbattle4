module

public import ParticleMeshJointTest

/-! # Products of contractive complex factors

A finite product of complex numbers in the closed unit disc changes by at most
the sum of the changes of its factors. The integrated form and the successive
large-prefix and large-population limits are stated for arbitrary probability
spaces varying with the row, so they apply to `runLaw D n` on `Noise D n`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

/-- A finite product of contractions is a contraction. -/
theorem mesh_prod_norm_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

/-- Telescoping bound for two finite products of contractions. -/
theorem mesh_prod_sub_le {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hgs := mesh_prod_norm_le s g fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc ‖f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i‖
        = ‖(f a - g a) * ∏ i ∈ s, g i + f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ := by
          congr 1; ring
      _ ≤ ‖f a - g a‖ * ‖∏ i ∈ s, g i‖ + ‖f a‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖f a - g a‖ * 1 + 1 * ∑ i ∈ s, ‖f i - g i‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hgs (norm_nonneg _))
            (mul_le_mul hfa h (norm_nonneg _) zero_le_one)
      _ = _ := by ring

/-- The `L¹` distance between two products of measurable contractions is at
most the sum of the `L¹` distances between their factors. -/
theorem mesh_prod_L1 {ι : Type} [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) (f g : ι → Ω → ℂ)
    (hf : ∀ i ∈ s, Measurable (f i)) (hg : ∀ i ∈ s, Measurable (g i))
    (bf : ∀ i ∈ s, ∀ ω, ‖f i ω‖ ≤ 1) (bg : ∀ i ∈ s, ∀ ω, ‖g i ω‖ ≤ 1) :
    (∫ ω, ‖(∏ i ∈ s, f i ω) - (∏ i ∈ s, g i ω)‖ ∂μ) ≤
      ∑ i ∈ s, ∫ ω, ‖f i ω - g i ω‖ ∂μ := by
  have hi : ∀ i ∈ s, Integrable (fun ω => ‖f i ω - g i ω‖) μ := fun i hi =>
    Integrable.of_bound ((hf i hi).sub (hg i hi)).norm.aestronglyMeasurable 2
      (ae_of_all _ fun ω => by
        rw [norm_norm]
        exact (norm_sub_le _ _).trans (by linarith [bf i hi ω, bg i hi ω]))
  rw [← integral_finsetSum s hi]
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => norm_nonneg _)
    (integrable_finsetSum s hi)
    (ae_of_all _ fun ω => mesh_prod_sub_le s (fun i => f i ω) (fun i => g i ω)
      (fun i hi => bf i hi ω) (fun i hi => bg i hi ω))

/-- Successive limits: if each factor is approximated in `L¹` in the
large-prefix and then large-population limit, so is the product. -/
theorem mesh_prod_tendsto {ι : Type} [DecidableEq ι] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (s : Finset ι) (A : ι → ∀ n, Ω n → ℂ) (B : ι → ℕ → ∀ n, Ω n → ℂ)
    (ha : ∀ i ∈ s, ∀ n, Measurable (A i n)) (hb : ∀ i ∈ s, ∀ j n, Measurable (B i j n))
    (ba : ∀ i ∈ s, ∀ n ω, ‖A i n ω‖ ≤ 1) (bb : ∀ i ∈ s, ∀ j n ω, ‖B i j n ω‖ ≤ 1)
    (h : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∫ ω, ‖A i n ω - B i j n ω‖ ∂μ n) ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (∫ ω, ‖(∏ i ∈ s, A i n ω) - (∏ i ∈ s, B i j n ω)‖ ∂μ n) ≤ ε := by
  obtain ⟨δ, hc, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (s.card + 1) = ε :=
    ⟨ε / (s.card + 1), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have h1 : ∀ᶠ j : ℕ in atTop, ∀ i ∈ s, ∀ᶠ n : ℕ in atTop,
      (∫ ω, ‖A i n ω - B i j n ω‖ ∂μ n) ≤ δ :=
    (eventually_all_finset s).2 fun i hi => h i hi δ hc
  filter_upwards [h1] with j hj
  filter_upwards [(eventually_all_finset s).2 hj] with n hn
  refine (mesh_prod_L1 (μ n) s (fun i => A i n) (fun i => B i j n) (fun i hi => ha i hi n)
    (fun i hi => hb i hi j n) (fun i hi => ba i hi n) (fun i hi => bb i hi j n)).trans ?_
  refine (Finset.sum_le_sum hn).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- A single limit: `L¹` convergence of each factor gives `L¹` convergence of
the product. -/
theorem mesh_prod_tendsto_zero {ι : Type} [DecidableEq ι] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (s : Finset ι) (A B : ι → ∀ n, Ω n → ℂ)
    (ha : ∀ i ∈ s, ∀ n, Measurable (A i n)) (hb : ∀ i ∈ s, ∀ n, Measurable (B i n))
    (ba : ∀ i ∈ s, ∀ n ω, ‖A i n ω‖ ≤ 1) (bb : ∀ i ∈ s, ∀ n ω, ‖B i n ω‖ ≤ 1)
    (h : ∀ i ∈ s, Tendsto (fun n => ∫ ω, ‖A i n ω - B i n ω‖ ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖(∏ i ∈ s, A i n ω) - (∏ i ∈ s, B i n ω)‖ ∂μ n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i ∈ s, ∫ ω, ‖A i n ω - B i n ω‖ ∂μ n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s h
  exact squeeze_zero (fun n => integral_nonneg fun ω => norm_nonneg _)
    (fun n => mesh_prod_L1 (μ n) s (fun i => A i n) (fun i => B i n) (fun i hi => ha i hi n)
      (fun i hi => hb i hi n) (fun i hi => ba i hi n) (fun i hi => bb i hi n)) hs

/-- The same successive limits in probability, in the form used by
`meshApprox_of_probability`. No measurability is needed. -/
theorem mesh_prod_probability {ι : Type} [DecidableEq ι] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (s : Finset ι) (A : ι → ∀ n, Ω n → ℂ) (B : ι → ℕ → ∀ n, Ω n → ℂ)
    (ba : ∀ i ∈ s, ∀ n ω, ‖A i n ω‖ ≤ 1) (bb : ∀ i ∈ s, ∀ j n ω, ‖B i j n ω‖ ≤ 1)
    (h : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | ε ≤ ‖A i n ω - B i j n ω‖} ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | ε ≤ ‖(∏ i ∈ s, A i n ω) - (∏ i ∈ s, B i j n ω)‖} ≤ ε := by
  obtain ⟨δ, hc, hd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (s.card + 1) = ε :=
    ⟨ε / (s.card + 1), by positivity, div_mul_cancel₀ _ (by positivity)⟩
  have h1 : ∀ᶠ j : ℕ in atTop, ∀ i ∈ s, ∀ᶠ n : ℕ in atTop,
      (μ n).real {ω | δ ≤ ‖A i n ω - B i j n ω‖} ≤ δ :=
    (eventually_all_finset s).2 fun i hi => h i hi δ hc
  filter_upwards [h1] with j hj
  filter_upwards [(eventually_all_finset s).2 hj] with n hn
  have hsub : {ω | ε ≤ ‖(∏ i ∈ s, A i n ω) - (∏ i ∈ s, B i j n ω)‖} ⊆
      ⋃ i ∈ s, {ω | δ ≤ ‖A i n ω - B i j n ω‖} := by
    intro ω (hω : ε ≤ ‖(∏ i ∈ s, A i n ω) - (∏ i ∈ s, B i j n ω)‖)
    by_contra hne
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hne
    have h2 := mesh_prod_sub_le s (fun i => A i n ω) (fun i => B i j n ω)
      (fun i hi => ba i hi n ω) (fun i hi => bb i hi j n ω)
    have h3 : ∑ i ∈ s, ‖A i n ω - B i j n ω‖ ≤ ∑ _i ∈ s, δ :=
      Finset.sum_le_sum fun i hi => (hne i hi).le
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    linarith
  calc (μ n).real {ω | ε ≤ ‖(∏ i ∈ s, A i n ω) - (∏ i ∈ s, B i j n ω)‖}
      ≤ (μ n).real (⋃ i ∈ s, {ω | δ ≤ ‖A i n ω - B i j n ω‖}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i ∈ s, (μ n).real {ω | δ ≤ ‖A i n ω - B i j n ω‖} :=
        measureReal_biUnion_finset_le s _
    _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum hn
    _ ≤ ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        linarith

end ParticleReview.Shrinking
