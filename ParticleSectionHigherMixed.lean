module

public import ParticleSectionJointLift
import RecordCutSupMoments

/-! # Mixed moments on the direct labelled rows

For a monomial of degree k, the sum of the absolute coordinates to power
2k dominates the squared monomial. This supplies uniform integrability
without assumptions about independence of coordinates. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Convergence of each mixed moment to the corresponding Gaussian integral.
The selected indices may repeat and the empty product is one. -/
def SectionMixedMoments (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ] {p : ℕ}
    (Y : ∀ n, DirectNoise X Ω n → Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ {k : ℕ} (j : Fin k → Fin p),
    let G := multivariateGaussian 0 M
    (∀ n, Integrable (fun ζ => ∏ a, Y n ζ (j a)) (directLaw π μ n)) ∧
    Integrable (fun z => ∏ a, z (j a)) G ∧
    Tendsto (fun n => ∫ ζ, ∏ a, Y n ζ (j a) ∂directLaw π μ n)
      atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))

variable {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ} {Y : ∀ n, DirectNoise X Ω n → Fin p → ℝ} {M : Matrix (Fin p) (Fin p) ℝ}

private theorem square_product_bound
    (hm : ∀ n i, Measurable (fun ζ => Y n ζ i))
    (hb : ∀ i (r : ℕ), 0 < r → ∃ C : ℝ, ∀ n,
      MemLp (fun ζ => Y n ζ i) r (directLaw π μ n) ∧
      lpNorm (fun ζ => Y n ζ i) r (directLaw π μ n) ≤ C)
    {k : ℕ} (j : Fin k → Fin p) :
    ∃ C : ℝ, ∀ n,
      Integrable (fun ζ => (∏ a, Y n ζ (j a))^2) (directLaw π μ n) ∧
      (∫ ζ, (∏ a, Y n ζ (j a))^2 ∂directLaw π μ n) ≤ C := by
  rcases k.eq_zero_or_pos with rfl|hk
  · exact ⟨1,fun n => by simp⟩
  have h2 : 0 < k*2 := by omega
  choose C hC using fun i => hb i (k*2) h2
  refine ⟨(∑ i, C i)^(k*2),fun n => ?_⟩
  let ν := directLaw π μ n
  let U (i : Fin p) := fun ω => ‖Y n ω i‖
  have hu (i) : MemLp (U i) (↑(k*2 : ℕ)) ν := (hC i n).1.norm
  have hs : MemLp (∑ i, U i) (↑(k*2 : ℕ)) ν := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (f := U) (fun i _ => hu i)
  have hl : lpNorm (∑ i, U i) (↑(k*2 : ℕ)) ν ≤ ∑ i, C i := by
    refine (lpNorm_sum_le (fun i _ => hu i) (by exact_mod_cast h2 : (1:ENNReal) ≤ ↑(k*2:ℕ))).trans
      (Finset.sum_le_sum fun i _ => ?_)
    unfold U
    rw [lpNorm_norm (hC i n).1.aestronglyMeasurable]
    exact (hC i n).2
  have hn ω : 0 ≤ (∑ i, U i) ω := by
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨hi,he⟩ := integral_nonneg_pow_bound h2 hn hs hl
  have hb ω : ‖(∏ a, Y n ω (j a))^2‖ ≤ (∑ i, U i) ω ^ (k*2) := by
    rw [norm_pow,pow_mul,norm_prod]
    apply pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have h (a : Fin k) : ‖Y n ω (j a)‖ ≤ (∑ i, U i) ω := by
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => U i ω) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (j a))
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun a _ => norm_nonneg _)
      (fun a _ => h a)
  have hm := (Finset.measurable_fun_prod Finset.univ fun a _ =>
    hm n (j a)).pow_const 2
  have h := hi.mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  exact ⟨h,(integral_mono h hi fun ω => (le_abs_self _).trans (hb ω)).trans he⟩

/-- Joint weak convergence and coordinate bounds in all positive integer
orders imply convergence of every fixed mixed moment on the same rows. -/
theorem SectionJointGaussian.mixed_moments (h : SectionJointGaussian π μ Y M)
    (hm : ∀ n i, Measurable (fun ζ => Y n ζ i))
    (hb : ∀ i (r : ℕ), 0 < r → ∃ C : ℝ, ∀ n,
      MemLp (fun ζ => Y n ζ i) r (directLaw π μ n) ∧
      lpNorm (fun ζ => Y n ζ i) r (directLaw π μ n) ≤ C) :
    SectionMixedMoments π μ Y M := by
  intro k j G
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin p) => ∏ a, z (j a)) :=
    continuous_finsetProd _ fun a _ => PiLp.continuous_apply _ _ _
  unfold SectionJointGaussian at h
  have hd := h.continuous_comp hc
  obtain ⟨B,hB⟩ := square_product_bound hm hb j
  refine ⟨?_,integral_tendsto_of_dist_and_row_sq_bound hd (B := B) hB⟩
  exact fun n => ((memLp_two_iff_integrable_sq
    (hd.forall_aemeasurable n).aestronglyMeasurable).mpr (hB n).1).integrable (by norm_num)

end ParticleReview.Growing
