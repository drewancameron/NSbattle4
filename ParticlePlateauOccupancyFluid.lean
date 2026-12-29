module

public import ParticlePlateauRank
public import ParticleTargetLaw

/-! # Fluid occupancy of a finite state

The live prior length is the part of the state's bin below the current
rank cutoff. The exact fraction has an explicit lower bound on a fixed
horizon, including when the final cutoff lies inside that bin.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d : ℕ} {M : Model d} {S : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U))

/-- Every realization gives the same mass on every state and coordinate. -/
theorem mass_eq_rank_of_realizes (T : Fin M.T → w.Transition)
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel)) : P.mass = w.rank := by
  funext y
  have hpre : {z | w.comparison y ≤ w.comparison z} = w.rank ⁻¹' Icc 0 (w.rank y) := by
    ext z
    simp only [mem_ofPred_eq, comparison, sub_le_sub_iff_left, mem_preimage, mem_Icc,
      (w.rank_mem z).1, true_and]
  have hsub : Icc 0 (w.rank y) ⊆ Ico (0 : ℝ) 1 :=
    fun _ hz => ⟨hz.1, hz.2.trans_lt (w.rank_mem y).2⟩
  rw [RankPresentation.mass, h.1, h.2.1, hpre, Measure.real,
    ← Measure.map_apply w.measurable_rank measurableSet_Icc, w.map_rank,
    Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left hsub,
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (w.rank_mem y).1]

theorem encode_eq_decode_of_realizes (T : Fin M.T → w.Transition)
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel)) :
    P.encode = w.decode ∘ M.mass := by
  funext x
  apply w.rank_injective
  rw [Function.comp_apply, w.rank_encode, ← w.mass_eq_rank_of_realizes P T h, P.mass_encode]

def stateTest (i : Fin m) : Fin m × U → ℝ := {x | x.1 = i}.indicator 1

theorem measurable_stateTest (i : Fin m) : Measurable (stateTest i) :=
  measurable_const.indicator (measurableSet_eq_fun measurable_fst measurable_const)

theorem rank_mem_bin_iff (x : Fin m × U) (i : Fin m) :
    w.rank x ∈ Ico (w.left i) (w.left i + w.p i) ↔ x.1 = i := by
  refine ⟨fun hx => by_contra fun h => ?_, fun h => h ▸ w.rank_bin x⟩
  exact Set.disjoint_left.mp (w.bins_disjoint h) (w.rank_bin x) hx

/-- The fluid fraction vanishes as soon as the cutoff reaches the left edge. -/
theorem state_fluid (hmass : P.mass = w.rank) (i : Fin m) (s : ℝ) :
    targetFluidMean P s (stateTest i) =
      max (min (w.p i) (r s - w.left i)) 0 / r s := by
  let A := Ico (w.left i) (min (w.left i + w.p i) (r s))
  have hA : MeasurableSet A := measurableSet_Ico
  have hsub : A ⊆ Ico (0 : ℝ) 1 :=
    Ico_subset_Ico (w.left_nonneg i) ((min_le_left _ _).trans (w.right_le_one i))
  have htest : (fun y => if P.mass y < r s then stateTest i y else 0) =
      (P.mass ⁻¹' A).indicator 1 := by
    funext y
    have hy : y ∈ P.mass ⁻¹' A ↔ y.1 = i ∧ P.mass y < r s := by
      rw [mem_preimage, hmass, ← w.rank_mem_bin_iff y i]
      simp only [A, mem_Ico, lt_min_iff, and_assoc]
    by_cases hs : P.mass y < r s <;> simp [stateTest, Set.indicator, hy, hs]
  rw [targetFluidMean, htest, integral_indicator_one (hA.preimage P.measurable_mass),
    Measure.real, ← Measure.map_apply P.measurable_mass hA, P.map_mass,
    Measure.restrict_congr_set Ioo_ae_eq_Ico, Measure.restrict_apply hA,
    inter_eq_self_of_subset_left hsub, Real.volume_Ico, ENNReal.toReal_ofReal',
    ← min_sub_sub_right, add_sub_cancel_left]

/-- Before the left edge is reached, the smaller of the initial fraction
and the normalized distance from the left edge to the cutoff at H gives
a lower bound at every intervening time. -/
theorem state_fluid_lower (hmass : P.mass = w.rank) (i : Fin m)
    {H s : ℝ} (hs : s ∈ Icc 0 H) :
    min (w.p i) ((r H - w.left i) / r H) ≤ targetFluidMean P s (stateTest i) := by
  have hr : 0 < r s := Real.exp_pos _
  have hH : 0 < r H := Real.exp_pos _
  have hle : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
  have hge : r H ≤ r s := Real.exp_le_exp.mpr (neg_le_neg hs.2)
  rw [w.state_fluid P hmass]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_left _ _) hr.le)
  rw [← min_div_div_right hr.le]
  apply min_le_min
  · rw [le_div_iff₀ hr]
    exact mul_le_of_le_one_right (w.pos i).le hle
  · rw [div_le_div_iff₀ hH hr]
    nlinarith [mul_le_mul_of_nonneg_left hge (w.left_nonneg i)]

end ParticleReview.Plateau.Weights
