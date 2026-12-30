module

public import ParticleMenuSwitch
public import ParticleMenuNativeSpread
public import ParticleMixKernel

/-! # A mixture weight fitted from finitely many survivor means

The weight at event k+1 is a continuous function of the means of a
finite list of features over all N−1 survivors of the labelled target
cloud. Listing squares and products as features allows the weight to
depend on the survivor covariance. No proposal or seed enters the decision. The reference
weight applies the same function to the strict cut means under the
target prior. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.Mix

/-- The fitted weight is the continuous function of the survivor means of
the listed features. -/
def fit {r : ℕ} {E : Type*} [MeasurableSpace E] (z : E → ℝ) (hz : Measurable z)
    (f : Fin r → E → ℝ) (hf : ∀ i, Measurable (f i))
    (g : (Fin r → ℝ) → Weight) (hg : Continuous g) : Menu.Selector E Weight where
  c _ _ X o := g fun i => Menu.physicalMean z (f i) X o
  measurable n _ := hg.measurable.comp
    (Measurable.of_eval fun i => Menu.measurable_physicalMean hz (hf i) n)

/-- The reference weight uses the strict cut means at physical time s. -/
def value {r : ℕ} {E : Type*} [MeasurableSpace E] (π : Measure E) (z : E → ℝ)
    (f : Fin r → E → ℝ) (g : (Fin r → ℝ) → Weight) (s : ℝ) : Weight :=
  g fun i => Menu.cutMean π z (f i) s

theorem fit_apply {r : ℕ} {E : Type*} [MeasurableSpace E] (z : E → ℝ) (hz : Measurable z)
    (f : Fin r → E → ℝ) (hf : ∀ i, Measurable (f i))
    (g : (Fin r → ℝ) → Weight) (hg : Continuous g) (n k : ℕ)
    (X : Label n → E) (o : OrderCode n) :
    (fit z hz f hf g hg).c n k X o = g fun i => Menu.physicalMean z (f i) X o := rfl

theorem value_apply {r : ℕ} {E : Type*} [MeasurableSpace E] (π : Measure E) (z : E → ℝ)
    (f : Fin r → E → ℝ) (g : (Fin r → ℝ) → Weight) (s : ℝ) :
    value π z f g s = g fun i => Menu.cutMean π z (f i) s := rfl

/-- Coordinatewise convergence in probability of a finite vector passes
through a continuous weight. The rows need not be measurable. -/
theorem vector_lln_at {r : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → Fin r → ℝ) (a : Fin r → ℝ)
    (g : (Fin r → ℝ) → Weight) (hg : ContinuousAt g a)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |X n ω i - a i|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ |(g (X n ω) : ℝ) - (g a : ℝ)|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hsum : Tendsto (fun n => ∑ i : Fin r, μ n {ω | δ ≤ |X n ω i - a i|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun i _ => h i δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le (μ n) _)
  by_contra hne
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hne
  have hlt : dist (g (X n ω)) (g a) < ε :=
    hd ((dist_pi_lt_iff hδ).mpr fun i => by simpa [Real.dist_eq] using hne i)
  rw [Subtype.dist_eq, Real.dist_eq] at hlt
  exact absurd hω (not_le.mpr hlt)

theorem vector_lln {r : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → Fin r → ℝ) (a : Fin r → ℝ)
    (g : (Fin r → ℝ) → Weight) (hg : Continuous g)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ n {ω | ε ≤ |X n ω i - a i|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ |(g (X n ω) : ℝ) - (g a : ℝ)|}) atTop (𝓝 0) :=
  vector_lln_at μ X a g hg.continuousAt h ε hε

end ParticleReview.Mix
