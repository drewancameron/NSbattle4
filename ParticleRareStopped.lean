module

public import ParticleRareWindow
public import ParticleRareEntry

/-! # A finite window following a random entry time

A is the event on which the index is used. Its slice at each k must be
known after k completed events. This permits a default index on paths
which never arrive. No lower bound on the probability of A is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Rare
variable {d : ℕ} (M : Model d) (n : ℕ) (τ : Noise M.toSamplerData n → ℕ)

def stoppedCount (m : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  window M n (τ ω) m ω

theorem measurable_stoppedCount (hτ : Measurable τ) (m : ℕ) :
    Measurable (stoppedCount M n τ m) := by
  have h : Measurable (fun p : Noise M.toSamplerData n × ℕ => window M n p.2 m p.1) :=
    measurable_from_prod_countable_left fun k =>
      Finset.measurable_fun_sum _ fun j _ => measurable_count M n (k+j)
  exact h.comp (measurable_id.prodMk hτ)

theorem integrable_stoppedCount (hτ : Measurable τ) (m : ℕ) :
    Integrable (stoppedCount M n τ m) (runLaw M.toSamplerData n) :=
  .of_bound (measurable_stoppedCount M n τ hτ m).aestronglyMeasurable
    (m * (M.T : ℝ)) (ae_of_all _ fun ω => (Real.norm_of_nonneg
      (window_mem M n (τ ω) m ω).1).trans_le (window_mem M n (τ ω) m ω).2)

/-- The integral inequality is the conditional bound after division by
the probability of A. It also applies to every further restriction by
information available at the stopped index. -/
theorem stoppedCount_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ (n m : ℕ) (τ : Noise M.toSamplerData n → ℕ),
      Measurable τ → ∀ A : Set (Noise M.toSamplerData n),
      (∀ k, MeasurableSet[completedFiltration M.toSamplerData n k] (A ∩ {ω | τ ω = k})) →
      (∀ ω ∈ A, currentMass M n ω (τ ω) ≤ r b) →
      (∫ ω in A, stoppedCount M n τ m ω ∂runLaw M.toSamplerData n) ≤
        (runLaw M.toSamplerData n).real A * ((m:ℝ) * (C * M.T * r b)) := by
  obtain ⟨C,hC,h⟩ := window_bound M
  refine ⟨C,hC,fun b hb n m τ hτ A hA hq => ?_⟩
  let B := fun k => A ∩ {ω | τ ω = k}
  have hm (k) : MeasurableSet (B k) := (completedFiltration M.toSamplerData n).le k _ (hA k)
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun ω hk hl => hkl (hk.2.symm.trans hl.2)
  have he : A = ⋃ k, B k := by ext ω; simp [B]
  have hi := integrable_stoppedCount M n τ hτ m
  have hc := integrable_const (μ := runLaw M.toSamplerData n) ((m:ℝ) * (C * M.T * r b))
  rw [← smul_eq_mul, ← setIntegral_const, he]
  refine hasSum_le (fun k => ?_) (hasSum_integral_iUnion hm hd hi.integrableOn)
    (hasSum_integral_iUnion hm hd hc.integrableOn)
  have eq : EqOn (stoppedCount M n τ m) (window M n k m) (B k) :=
    fun ω hω => by rw [stoppedCount, show τ ω = k from hω.2]
  rw [setIntegral_congr_fun (hm k) eq]
  exact h b hb n k m (B k) (hA k) fun ω hω => by
    rw [← show τ ω = k from hω.2]
    exact hq ω hω.1

/-- The probability of at least one accepted proposal is bounded by the
expected count, on the same event A. -/
theorem any_le_count (hτ : Measurable τ) (m : ℕ) (A : Set (Noise M.toSamplerData n)) :
    (runLaw M.toSamplerData n).real (A ∩ {ω | stoppedCount M n τ m ω ≠ 0}) ≤
      ∫ ω in A, stoppedCount M n τ m ω ∂runLaw M.toSamplerData n := by
  let B := {ω | stoppedCount M n τ m ω ≠ 0}
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_stoppedCount M n τ hτ m) measurable_const).compl
  have h : (runLaw M.toSamplerData n).real (A ∩ B) =
      ∫ ω in A, B.indicator (fun _ => (1:ℝ)) ω ∂runLaw M.toSamplerData n := by
    rw [setIntegral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  rw [h]
  apply integral_mono ((integrable_const _).indicator hB) (integrable_stoppedCount M n τ hτ m).integrableOn
  intro ω
  by_cases hω : ω ∈ B
  · rw [indicator_of_mem hω]
    exact window_one_le M n (τ ω) m ω hω
  · rw [indicator_of_notMem hω]
    exact (window_mem M n (τ ω) m ω).1

end ParticleReview.Rare
