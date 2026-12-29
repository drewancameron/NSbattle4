module

public import ParticleMeshBirthLaw
import RefreshWalk
import RefreshSourceVariance

/-! # Birth estimates for half-open intervals of rescaled rank

Subtract the two strict cuts before applying the walk or the live
average. A tie with the lower endpoint belongs to this cell. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a b : ℝ} {m : Point d}

def meshCell (M : Model d) (a b : ℝ) (n : ℕ) (x : Point d) :=
  if population n * M.mass x ∈ Ico a b then (1:ℝ) else 0

theorem meshCell_eq (M : Model d) (hab : a ≤ b) (n : ℕ) :
    meshCell M a b n = fun x =>
      rankMark M (b/population n) x - rankMark M (a/population n) x := by
  funext x
  have hn : 0 < population n := by unfold population; positivity
  simp only [meshCell,mem_Ico,rankMark,cutTest,lt_div_iff₀' hn]
  split_ifs <;> grind

theorem meshCell_measurable (M : Model d) (a b : ℝ) (n : ℕ) :
    Measurable (meshCell M a b n) :=
  Measurable.ite ((M.measurable_mass.const_mul _) measurableSet_Ico)
    measurable_const measurable_const

theorem meshCell_bound (M : Model d) (a b : ℝ) (n : ℕ) (x : Point d) :
    |meshCell M a b n x| ≤ 1 := by unfold meshCell; split <;> simp

theorem meshCell_prior (M : Model d) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)
    (hb : b ≤ population n) :
    (∫ x, meshCell M a b n x ∂M.prior) = (b-a)/population n := by
  have hn : 0 < population n := by unfold population; positivity
  have hi (t) : Integrable (rankMark M t) M.prior :=
    .of_bound (rankMark_measurable M _).aestronglyMeasurable 1 (ae_of_all _ (rankMark_bound M _))
  rw [meshCell_eq M hab,integral_sub (hi _) (hi _),
    integral_rankMark M ⟨div_nonneg (ha.trans hab) hn.le,(div_le_one hn).mpr hb⟩,
    integral_rankMark M ⟨div_nonneg ha hn.le,(div_le_one hn).mpr (hab.trans hb)⟩,sub_div]

theorem meshCell_prediction_eq (S : RefreshSchedule M) (hab : a ≤ b) {n : ℕ}
    (X : Label n → Point d) (o : OrderCode n) :
    survivorRefreshMean M S.moves X o (meshCell M a b n) =
      survivorRefreshMean M S.moves X o (rankMark M (b/population n)) -
      survivorRefreshMean M S.moves X o (rankMark M (a/population n)) := by
  have h (v x) : refreshProduct M S.moves v (meshCell M a b n) x =
      refreshProduct M S.moves v (rankMark M (b/population n)) x -
      refreshProduct M S.moves v (rankMark M (a/population n)) x := by
    have hi (t : ℝ) : Integrable (fun w => rankMark M t (S.walk v x w))
        (Measure.pi (fun _ : Fin M.T => M.toSamplerData.proposal.prod unitDraw)) :=
      .of_bound ((rankMark_measurable M _).comp (S.measurable_walk measurable_const
        measurable_const measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun _ =>
          rankMark_bound M _ _)
    rw [← S.integral_walk v x _ (meshCell_measurable M _ _ _) (meshCell_bound M _ _ _),
      ← S.integral_walk v x _ (rankMark_measurable M _) (rankMark_bound M _),
      ← S.integral_walk v x _ (rankMark_measurable M _) (rankMark_bound M _),
      meshCell_eq M hab,integral_sub (hi _) (hi _)]
  simp only [survivorRefreshMean,h,Finset.sum_sub_distrib,sub_div]

theorem mesh_birth_error_nonneg (hm : M.V m = 0) (ha : 0 ≤ a) (J : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∫ ω,
      |meshPrediction M a n ω k - meshRate M m a n ω k| ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have he : rankMark M 0 = fun _ => 0 := by
      funext x
      exact ite_eq_right (show 0 ≤ M.mass x from ENNReal.toReal_nonneg).not_gt
    simp [meshPrediction,meshRate,he,RefreshSchedule.survivorRefreshMean_zero,
      RefreshSchedule.liveMean]
  exact mesh_birth_error hm h J

def meshCellPrediction (M : Model d) (a b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :=
  let S := RefreshSchedule.gaussian M
  survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 (meshCell M a b n)

def meshCellRate (M : Model d) (m : Point d) (a b : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :=
  let h := rareHolding M (k / population n) m
  h * (RefreshSchedule.gaussian M).liveMean n ω k (meshCell M a b n) +
    (1-h)*((b-a)/population n)/remainingWeight n k

theorem meshCellRate_eq (M : Model d) (m : Point d) (hab : a ≤ b) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    meshCellRate M m a b n ω k = meshRate M m b n ω k - meshRate M m a n ω k := by
  simp only [meshCellRate,meshRate,meshCell_eq M hab,RefreshSchedule.liveMean,
    Finset.sum_sub_distrib,sub_div]
  ring

/-- One integrated prediction bound for any half-open rank cell.
This includes a zero left endpoint and an empty interval. -/
theorem mesh_cell_birth_error (hm : M.V m = 0) (ha : 0 ≤ a) (hab : a ≤ b) (J : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∫ ω,
      |meshCellPrediction M a b n ω k - meshCellRate M m a b n ω k|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have hl := (mesh_birth_error_nonneg hm (ha.trans hab) J).add (mesh_birth_error_nonneg hm ha J)
  rw [zero_add] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hi (t) := ((meshPrediction_integrable M t n k).sub (meshRate_integrable M m t n k)).abs
  simp only [Pi.sub_apply] at hi
  rw [← integral_add (hi b) (hi a)]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hi b).add (hi a))
  refine ae_of_all _ fun ω => ?_
  simp only [meshCellPrediction,meshCell_prediction_eq _ hab,meshCellRate_eq M m hab,
    meshPrediction,Pi.add_apply]
  rw [sub_sub_sub_comm]
  exact abs_sub ..

/-- The same original row serves every cell in a fixed finite grid.
The sum requires no independence between cells. -/
theorem mesh_grid_birth_error (hm : M.V m = 0) {ι : Type*} (I : Finset ι)
    (l u : ι → ℝ) (hl : ∀ i ∈ I, 0 ≤ l i) (hu : ∀ i ∈ I, l i ≤ u i) (J : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∑ i ∈ I, ∫ ω,
      |meshCellPrediction M (l i) (u i) n ω k - meshCellRate M m (l i) (u i) n ω k|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  simp_rw [Finset.sum_comm (t := I)]
  simpa using tendsto_finsetSum I (fun i hi => mesh_cell_birth_error hm (hl i hi) (hu i hi) J)

end ParticleReview.Shrinking
