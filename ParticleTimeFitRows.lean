module

public import ParticleTimeMomentRank
public import ParticleTimeMomentSupport

/-! # Rank moments along a convergent sequence of positive masses

The rank average at the first strict hit is indexed here by a positive
mass `u`, with tolerance `u / Z / N` on row `N`. Along any sequence of
masses converging to a positive limit `x` the weak limit is the mesh
rank law at mass `x`. For powers at most one the first two moments
and the variance converge as well.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {p : ℝ}

/-- The live average of the `p`th powers of the population-scaled ranks
at the first strict hit with tolerance `u / Z / N`. -/
def timeRankSample (p : ℝ) (n : ℕ) (u : Set.Ioi (0:ℝ)) (ω : Noise M.toSamplerData n) : ℝ :=
  meshMoment M p n ω (stopIndex M.toSamplerData n ω (u.val / M.evidence / population n))

private theorem time_rank_evidence_pos : 0 < M.evidence := by
  simpa only [one_mul] using meshMass_pos M one_pos

private theorem time_rank_tolerance_pos (a : ℕ → Set.Ioi (0:ℝ)) (n : ℕ) :
    0 < (a n).val / M.evidence / population n :=
  div_pos (div_pos (a n).property (time_rank_evidence_pos M))
    (by unfold population; positivity)

private theorem time_rank_ratio (a : ℕ → Set.Ioi (0:ℝ)) (x : Set.Ioi (0:ℝ))
    (ha : Tendsto a atTop (𝓝 x)) :
    Tendsto (fun n => population n * ((a n).val / M.evidence / population n)) atTop
      (𝓝 (x.val / M.evidence)) := by
  have hn (n) : 0 < population n := by unfold population; positivity
  have hv : Tendsto (fun n => (a n).val) atTop (𝓝 x.val) :=
    (continuous_subtype_val.tendsto x).comp ha
  exact (hv.div_const M.evidence).congr fun n =>
    (mul_div_cancel₀ ((a n).val / M.evidence) (hn n).ne').symm

private theorem time_rank_weak_of_mass {δ : ℕ → ℝ} {ρ y : ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : 0 < ρ) (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hp : 0 < p)
    (hy : 0 < y) (e : y = ρ * M.evidence) :
    TendstoInDistribution
      (fun n ω => meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n))) atTop id
      (runLaw M.toSamplerData) (meshRankLaw M hy hp : Measure ℝ) := by
  subst e
  have ha := (mesh_hit_joint M hδ hr hρ hp).continuous_comp continuous_fst
  refine ⟨ha.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Function.comp_def,id_eq,Measure.map_fst_prod,measure_univ,
    one_smul,Measure.map_id] using ha.tendsto

private theorem time_rank_rows_of_mass {δ : ℕ → ℝ} {ρ y : ℝ} (hδ : ∀ n, 0 < δ n)
    (hr : 0 < ρ) (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hp : 0 < p)
    (hp1 : p ≤ 1) (hy : 0 < y) (e : y = ρ * M.evidence) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)))
      (meshRankLaw M hy hp : Measure ℝ) id := by
  subst e
  exact mesh_rank_moments M hδ hr hρ hp hp1

/-- Convergence of the mean, second moment and variance of the rank
average along masses converging to a positive limit. -/
theorem time_rank_rows (hp : 0 < p) (hp1 : p ≤ 1) (a : ℕ → Set.Ioi (0:ℝ))
    (x : Set.Ioi (0:ℝ)) (ha : Tendsto a atTop (𝓝 x)) :
    TimeMoments (runLaw M.toSamplerData) (fun n => timeRankSample M p n (a n))
      (meshRankLaw M x.property hp : Measure ℝ) id :=
  time_rank_rows_of_mass M (time_rank_tolerance_pos M a)
    (div_pos x.property (time_rank_evidence_pos M)) (time_rank_ratio M a x ha) hp hp1
    x.property (div_mul_cancel₀ x.val (time_rank_evidence_pos M).ne').symm

/-- The weak limit of the rank average along masses converging to a
positive limit, for every positive power. -/
theorem time_rank_weak (hp : 0 < p) (a : ℕ → Set.Ioi (0:ℝ)) (x : Set.Ioi (0:ℝ))
    (ha : Tendsto a atTop (𝓝 x)) :
    TendstoInDistribution (fun n => timeRankSample M p n (a n)) atTop id
      (runLaw M.toSamplerData) (meshRankLaw M x.property hp : Measure ℝ) :=
  time_rank_weak_of_mass M (time_rank_tolerance_pos M a)
    (div_pos x.property (time_rank_evidence_pos M)) (time_rank_ratio M a x ha) hp
    x.property (div_mul_cancel₀ x.val (time_rank_evidence_pos M).ne').symm

end ParticleReview.Shrinking
