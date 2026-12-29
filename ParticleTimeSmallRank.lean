module

public import ParticleTimeSmallRows

/-! # The small-mass endpoint of the mesh rank law

For each test, choose rows approximating the table at the prescribed masses.
At unselected indices retain the original sequence of masses, which also
tends to zero. The submesh rank theorem applies to this entire sequence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure

private theorem small_diagonal (F : ℕ → Ioi (0:ℝ) → ℝ) (G : Ioi (0:ℝ) → ℝ) (L : ℝ)
    (hfixed : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (G a)))
    (hrows : ∀ v : ℕ → Ioi (0:ℝ), Tendsto (fun n => (v n).val) atTop (𝓝 0) →
      Tendsto (fun n => F n (v n)) atTop (𝓝 L))
    (u : ℕ → Ioi (0:ℝ)) (hz : Tendsto (fun n => (u n).val) atTop (𝓝 0)) :
    Tendsto (fun n => G (u n)) atTop (𝓝 L) := by
  have h (k : ℕ) : ∀ᶠ n in atTop, dist (F n (u k)) (G (u k)) < 1 / ((k:ℝ)+1) :=
    Metric.tendsto_nhds.mp (hfixed (u k)) _ (by positivity)
  obtain ⟨j,hj,he⟩ := extraction_forall_of_eventually h
  let v := Function.extend j u u
  have hv (k) : v (j k) = u k := hj.injective.extend_apply u u k
  have hz' : Tendsto (fun n => (v n).val) atTop (𝓝 0) := by
    intro U hU
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually_mem hU)
    refine mem_atTop_sets.mpr ⟨j N,fun n hn => ?_⟩
    change (v n).val ∈ U
    by_cases h' : ∃ k, j k = n
    · obtain ⟨k,rfl⟩ := h'
      rw [hv]
      exact hN k (hj.le_iff_le.mp hn)
    rw [show v n = u n from Function.extend_apply' _ _ _ h']
    exact hN n ((hj.id_le N).trans hn)
  have hl : Tendsto (fun k => F (j k) (u k)) atTop (𝓝 L) :=
    ((hrows v hz').comp hj.tendsto_atTop).congr fun k => congrArg (F (j k)) (hv k)
  exact hl.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (he k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

/-- The rank table has an exponential-power endpoint as mass decreases
to zero, without any restriction on dimension. -/
theorem small_rank {d : ℕ} (M : Model d) (x : Point d) : SmallRank M x := by
  intro hx u hz
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (measurable_id.const_mul _).aemeasurable) aemeasurable_id).mpr ?_
  intro f
  let p := peakExponent M
  refine small_diagonal (fun n a => ∫ ω, f (smallScale a.val ^ p * timeRankSample M p n a ω)
    ∂runLaw M.toSamplerData n)
    (fun a => ∫ y, f (smallScale a.val ^ p * y) ∂rankLaw M a)
    (∫ y, f y ∂finePowerLaw (fineRate_pos M x) 1 p) ?_ ?_ u hz
  · intro a
    have h := (time_rank_weak M (peakExponent_pos M) (fun _ => a) a tendsto_const_nhds
      ).continuous_comp (continuous_id'.const_mul (smallScale a.val ^ p))
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h f
  · intro v hv
    have h := small_rank_rows M hx v hv (peakExponent_pos M)
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h f

end ParticleReview.Shrinking.TimeClosure
