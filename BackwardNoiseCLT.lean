module

public import BirthTestCLT
public import BackwardBirthBracket
public import InitialBirthCLT

/-! # Fixed-time CLT for the initial and birth terms of the backward field -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- One initial empirical projection and one completed birth sum, on the same row,
have a Gaussian sum with the sum of their limiting variances. -/
theorem initial_eventBirth_clt (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {g : Point d → ℝ} (hg : Measurable g) (h₂ : MemLp g 2 M.prior)
    (f : ℝ → Point d → ℝ) (hf : ∀ s ∈ Icc 0 H, Measurable (f s))
    {B : ℝ} (hb : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (uf : UniformTimeTest H f)
    (t : ClockInterval H) :
    let D := M.toSamplerData
    let S (n : ℕ) (ω : Noise D n) := (∑ k ∈ Finset.range (completed n t),
      birthInnovation D n k (f (((k+1 : ℕ) : ℝ) / population n)) ω) / Real.sqrt (population n)
    let v := ∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (f s) (f s)
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (liveMean D n ω 0 g - ∫ x, g x ∂M.prior) + S n ω) atTop id (runLaw D)
      (gaussianReal 0 (variance g M.prior + v).toNNReal) := by
  intro D S v
  apply initial_add_of_birth_factorization D hg h₂ S
    (eventBirth_clt M hH f hf hb uf t).forall_aemeasurable
  · apply intervalIntegral.integral_nonneg t.2.1
    intro s hs
    let s' : ClockInterval H := ⟨s, hs.1, hs.2.trans t.2.2⟩
    exact (fluidLiveVariance_bounds M hH s' (hf _ s'.2) (hb _ s'.2)).1
  · intro A hA bA u
    simpa only [S, div_mul_eq_mul_div, mul_div_assoc] using
      eventBirth_charFun M hH f hf hb uf t A hA bA u

/-- Initial empirical noise and completed birth innovations for one backward test. -/
def backwardNoise (M : Model d) (t : ℝ) (f : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (liveMean M.toSamplerData n ω 0 (backward M 0 t f) -
    ∫ x, backward M 0 t f x ∂M.prior) +
  (∑ k ∈ Finset.range (completed n t), birthInnovation M.toSamplerData n k
    (backward M (((k+1 : ℕ) : ℝ) / population n) t f) ω) / Real.sqrt (population n)

/-- The manuscript's backward-tested driving fluctuation at one terminal time.
The initial cloud and the innovations are taken from the same actual run. -/
theorem backwardNoise_clt (M : Model d) {m : Point d} (hm : M.V m = 0)
    (hτ : ∀ (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ), Measurable g →
      (∃ C : ℝ, ∀ x, |g x| ≤ C) → tau M a g = M.massAngularTrace m a g)
    {t : ℝ} (ht : 0 ≤ t) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    TendstoInDistribution (backwardNoise M t f) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (xiCov M t f t f).toNNReal) := by
  unfold backwardNoise
  let g := backward M 0 t f
  obtain ⟨hF, ⟨B,hB⟩,uF⟩ := backward_testCurve M hm hτ ht le_rfl f hf bf
  have h₀ : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hg : MemLp g 2 M.prior := .of_bound (hF 0 h₀).aestronglyMeasurable B
    (ae_of_all _ (hB 0 h₀))
  have h := initial_eventBirth_clt M ht (hF 0 h₀) hg (fun s => backward M s t f)
    hF hB uF ⟨t, ht, le_rfl⟩
  have hv : variance g M.prior = testCov (fun h => ∫ x, h x ∂M.prior) g g := by
    rw [← covariance_self hg.aemeasurable, covariance_eq_sub hg hg]
    rfl
  simpa only [xiCov, min_self, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, hv, g] using h

end NestedSampling
