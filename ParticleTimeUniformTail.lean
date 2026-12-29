module

public import ParticleTimeClosureDefs
import Mathlib.Probability.CDF

/-! # Uniform convergence of strict upper tails

At an atomless weak limit we can bracket the tails locally by two
fixed continuity sets. Compactness combines the brackets on a bounded
interval. The two exterior rays need only the endpoint estimates.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure

/-- Combine neighbourhood bounds with possibly different row thresholds. -/
theorem eventually_on_compact {A ι : Type*} [TopologicalSpace A] {l : Filter ι}
    {K : Set A} (hK : IsCompact K) {p : ι → A → Prop}
    (h : ∀ a ∈ K, ∃ U ∈ 𝓝 a, ∀ᶠ i in l, ∀ b ∈ U, p i b) :
    ∀ᶠ i in l, ∀ a ∈ K, p i a := by
  refine hK.induction_on (p := fun S => ∀ᶠ i in l, ∀ a ∈ S, p i a)
    (by simp) ?_ ?_ ?_
  · intro S T hST hT
    filter_upwards [hT] with i hi a ha using hi a (hST ha)
  · intro S T hS hT
    filter_upwards [hS, hT] with i hi hj a ha
    exact ha.elim (hi a) (hj a)
  · intro a ha
    obtain ⟨U,hU,hu⟩ := h a ha
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,hu⟩

/-- Weak convergence to an atomless real law gives one tail bound for every
real threshold. The approximating laws may have atoms. -/
theorem uniform_tail_weak {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (h : Tendsto P l (𝓝 Q))
    (hQ : NullSingletonClass (Q : Measure ℝ)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ y : ℝ,
      |(P i : Measure ℝ).real (Ioi y) - (Q : Measure ℝ).real (Ioi y)| < ε := by
  let F (R : ProbabilityMeasure ℝ) (y : ℝ) := (R : Measure ℝ).real (Ioi y)
  have hm (R : ProbabilityMeasure ℝ) : Antitone (F R) :=
    fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)
  have hfixed (y : ℝ) : ∀ᶠ i in l, |F (P i) y - F Q y| < ε / 2 := by
    have hf : (Q : Measure ℝ) (frontier (Ioi y)) = 0 := by
      rw [frontier_Ioi]
      exact measure_singleton y
    have ht : Tendsto (fun i => F (P i) y) l (𝓝 (F Q y)) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hf)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht _ (half_pos he)
  have hmid (a b : ℝ) : ∀ᶠ i in l, ∀ y ∈ Icc a b, |F (P i) y - F Q y| < ε := by
    refine eventually_on_compact isCompact_Icc fun t _ => ?_
    obtain ⟨s,u,hs,hu,hw⟩ := time_fit_upper_window (Q : Measure ℝ) t (half_pos he)
    change F Q s ≤ F Q u + ε / 2 at hw
    refine ⟨Ioo s u,Ioo_mem_nhds hs hu,?_⟩
    filter_upwards [hfixed s,hfixed u] with i h₁ h₂ y hy
    rw [abs_lt] at h₁ h₂ ⊢
    exact ⟨by linarith only [h₂.1,hw,hm (P i) hy.2.le,hm Q hy.1.le],
      by linarith only [h₁.2,hw,hm (P i) hy.1.le,hm Q hy.2.le]⟩
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot (Q : Measure ℝ)).eventually_lt_const (half_pos he)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop (Q : Measure ℝ)).eventually_const_lt
    (sub_lt_self 1 (half_pos he))).exists
  have hc (y : ℝ) : F Q y = 1 - cdf (Q : Measure ℝ) y := by
    unfold F
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  filter_upwards [hmid a b,hfixed a,hfixed b] with i hi h₁ h₂ y
  change |F (P i) y - F Q y| < ε
  rcases le_total a y with hay | hya
  · rcases le_total y b with hyb | hby
    · exact hi y ⟨hay,hyb⟩
    rw [abs_lt] at h₂ ⊢
    exact ⟨by linarith only [hb,hc b,hm Q hby,show 0 ≤ F (P i) y from measureReal_nonneg,he],
      by linarith only [hb,hc b,h₂.2,hm (P i) hby,show 0 ≤ F Q y from measureReal_nonneg]⟩
  rw [abs_lt] at h₁ ⊢
  exact ⟨by linarith only [ha,hc a,h₁.1,hm (P i) hya,show F Q y ≤ 1 from measureReal_le_one],
    by linarith only [ha,hc a,hm Q hya,show F (P i) y ≤ 1 from measureReal_le_one,he]⟩

/-- Uniform tail convergence for random variables on varying probability spaces. -/
theorem uniform_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {X : ∀ n, Ω n → ℝ}
    (hX : TendstoInDistribution X atTop id P Q) (hQ : NullSingletonClass Q)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℝ, |(P n).real {ω | y < X n ω} - Q.real (Ioi y)| < ε := by
  have hQ' : NullSingletonClass (Q.map id) := by rwa [Measure.map_id]
  filter_upwards [uniform_tail_weak hX.tendsto hQ' ε he] with n hn y
  have h := hn y
  change |((P n).map (X n)).real (Ioi y) - (Q.map id).real (Ioi y)| < ε at h
  rw [Measure.map_id, Measure.real, Measure.map_apply_of_aemeasurable
    (hX.forall_aemeasurable n) measurableSet_Ioi] at h
  exact h

end ParticleReview.Shrinking.TimeClosure
