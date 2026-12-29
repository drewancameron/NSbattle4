module

public import ParticleShrinkingPosterior

/-! # Posterior estimates at a data-dependent tolerance

The tolerance can be chosen from the entire row. The uniform event over
all completed indices controls the selected index without independence
or a rate assumption on the tolerance. For a measurable positive tolerance
the selected index and the resulting ratio are both measurable. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B ε : ℝ}
    {δ : ∀ n, Noise M.toSamplerData n → ℝ}

/-- Use the first strictly qualifying event for the supplied positive tolerance. -/
def stoppedPosterior (f : Point d → ℝ) (hδ : ∀ n ω, 0 < δ n ω)
    (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  gridPosterior S f n ω (index S (hδ n ω) n ω)

theorem stoppedPosterior_eq (f : Point d → ℝ) (hδ : ∀ n ω, 0 < δ n ω)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    stoppedPosterior S f hδ n ω = gridPosterior S f n ω (S.stopIndex n ω (δ n ω)) := by
  rw [stoppedPosterior, index, PositivePayoff.likelihood_index]

theorem measurable_toleranceIndex (hδ : ∀ n ω, 0 < δ n ω)
    (hm : ∀ n, Measurable (δ n)) (n : ℕ) :
    Measurable (fun ω => index S (hδ n ω) n ω) := by
  let g := PositivePayoff.likelihood M
  apply measurable_of_Iic
  intro k
  have he : (fun ω => index S (hδ n ω) n ω) ⁻¹' Iic k =
      ⋃ j ∈ Icc 1 k, {ω | g.live S n ω j < δ n ω * g.dead S n ω j} := by
    ext ω
    simp only [mem_preimage, mem_Iic, index, PositivePayoff.index_le_iff,
      mem_iUnion, mem_ofPred_eq, exists_prop, g]
  rw [he]
  apply MeasurableSet.biUnion (Set.to_countable _)
  intro j _
  have hd : Measurable (fun ω => g.dead S n ω j) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (g.measurable.comp (S.measurable_deleted n (i+1))).const_mul _
  exact measurableSet_lt ((measurable_scheduled_liveMean S g.measurable n j).const_mul
    (remainingWeight n j)) ((hm n).mul hd)

theorem measurable_stoppedPosterior (hf : Measurable f)
    (hδ : ∀ n ω, 0 < δ n ω) (hm : ∀ n, Measurable (δ n)) (n : ℕ) :
    Measurable (stoppedPosterior S f hδ n) := by
  let F := fun p : Noise M.toSamplerData n × ℕ => gridPosterior S f n p.1 p.2
  have hF : Measurable F :=
    measurable_from_prod_countable_left (f := F) (fun k => measurable_gridPosterior S hf n k)
  change Measurable (F ∘ fun ω => (ω, index S (hδ n ω) n ω))
  exact hF.comp (measurable_id.prodMk (measurable_toleranceIndex S hδ hm n))

/-- The constant works for every choice of positive tolerances, even
simultaneously across choices on the uniform event for the grid. -/
theorem stoppedPosterior_bound (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ∀ n, Noise M.toSamplerData n → ℝ} (hδ : ∀ n ω, 0 < δ n ω) n,
      (runLaw M.toSamplerData n).real {ω | ε ≤ |stoppedPosterior S f hδ n ω -
        posteriorMean M f|} ≤ C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := gridPosterior_uniform_bound S hrev hf bf hε p hp
  refine ⟨C,hC,fun {_} hδ n => le_trans (measureReal_mono ?_) (h n)⟩
  exact fun ω hω => ⟨index S (hδ n ω) n ω,hω⟩

theorem stoppedPosterior_lln (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (hδ : ∀ n ω, 0 < δ n ω) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ε ≤
      |stoppedPosterior S f hδ n ω - posteriorMean M f|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_
    (gridPosterior_uniform_lln S hrev hf bf hε)
  exact fun n => measureReal_mono fun ω hω => ⟨index S (hδ n ω) n ω,hω⟩

end ParticleReview.Shrinking
