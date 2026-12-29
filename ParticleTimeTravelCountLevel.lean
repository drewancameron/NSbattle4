module

public import Challenge
import PotentialLevels
import Mathlib.Topology.Order.Monotone

/-! # Selecting local likelihood levels from the midpoint population

The requested volume is measured in the ball about the current label.
The first level attaining it is jointly measurable in that location
and the score of the worst label. The upper endpoint one serves as a
default when the target cannot be reached.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {R ε s q : ℝ} {x : Point d}

/-- Local volume from score s inclusive up to score q exclusive. -/
def timeTravelStrip (R : ℝ) (x : Point d) (s q : ℝ) : ℝ :=
  volume.real (ball x (2*R) ∩ {y | s ≤ M.likelihood y ∧ M.likelihood y < q})

theorem measurable_timeTravelStrip (R q : ℝ) :
    Measurable (fun p : Point d × ℝ => timeTravelStrip M R p.1 p.2 q) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hm : MeasurableSet {p : (Point d × ℝ) × Point d |
      p.2 ∈ ball p.1.1 (2*R) ∧ p.1.2 ≤ M.likelihood p.2 ∧ M.likelihood p.2 < q} := by
    simp only [mem_ball]
    exact (measurableSet_lt (measurable_snd.dist measurable_fst.fst) measurable_const).inter
      ((measurableSet_le measurable_fst.snd (hL.comp measurable_snd)).inter
        (measurableSet_lt (hL.comp measurable_snd) measurable_const))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

theorem timeTravelStrip_mono (R : ℝ) (x : Point d) (s : ℝ) :
    Monotone (timeTravelStrip M R x s) := by
  intro p q hp
  exact measureReal_mono (fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.trans_le hp⟩)
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)

theorem time_travel_level_null (q : ℝ) : volume {y | M.likelihood y = q} = 0 := by
  rcases eq_empty_or_nonempty {y | M.likelihood y = q} with h|⟨z,hz⟩
  · rw [h,measure_empty]
  refine measure_mono_null ?_ (M.volume_potential_level (M.V z))
  intro y hy
  have he : M.likelihood y = M.likelihood z := Eq.trans hy (Eq.symm hz)
  apply le_antisymm <;> apply le_of_not_gt
  · exact fun h => he.not_lt ((M.likelihood_lt_iff_mass_lt _ _).mpr
      ((M.mass_lt_iff_potential_lt _ _).mpr h))
  exact fun h => he.not_gt ((M.likelihood_lt_iff_mass_lt _ _).mpr
    ((M.mass_lt_iff_potential_lt _ _).mpr h))

theorem continuous_timeTravelStrip (R : ℝ) (x : Point d) (s : ℝ) :
    Continuous (timeTravelStrip M R x s) := by
  let D := ball x (2*R) ∩ {y | s ≤ M.likelihood y}
  let μ := volume.restrict D
  have hfin : volume D ≠ ⊤ := measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin.lt_top⟩
  let B (q : ℝ) := {y | M.likelihood y < q}
  have hm (q : ℝ) : MeasurableSet (B q) :=
    measurableSet_lt M.toSamplerData.likelihood_measurable measurable_const
  let f (q : ℝ) := (B q).indicator (fun _ => (1:ℝ))
  have he : timeTravelStrip M R x s = fun q => ∫ y, f q y ∂μ := by
    ext q
    unfold f μ
    rw [integral_indicator (hm q),setIntegral_const,smul_eq_mul,mul_one,
      measureReal_restrict_apply (hm q),inter_comm,show D ∩ B q =
      ball x (2*R) ∩ {y | s ≤ M.likelihood y ∧ M.likelihood y < q} from inter_assoc ..]
    rfl
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun p =>
      (measurable_const.indicator (hm p)).aestronglyMeasurable
  · exact Eventually.of_forall fun p => ae_of_all _ fun y => by
      by_cases h : y ∈ B p <;> simp [f,h]
  · exact integrable_const _
  · have ha : ∀ᵐ y ∂μ, M.likelihood y ≠ q :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (time_travel_level_null M q))
    filter_upwards [ha] with y hy
    apply tendsto_nhds_of_eventually_eq
    rcases hy.lt_or_gt with h|h
    · filter_upwards [lt_mem_nhds h] with p hp
      simp [f,B,show M.likelihood y < p from hp,h]
    filter_upwards [gt_mem_nhds h] with p hp
    exact (indicator_of_notMem (show y ∉ B p from not_lt.mpr (le_of_lt hp)) _).trans
      (indicator_of_notMem (show y ∉ B q from h.not_gt) _).symm

def timeTravelGoals (R ε : ℝ) (x : Point d) (s : ℝ) : Set ℝ :=
  {q | 1 ≤ q ∨ s ≤ q ∧ ε ≤ timeTravelStrip M R x s q}

private theorem timeTravelGoals_below : BddBelow (timeTravelGoals M R ε x s) := by
  refine ⟨min 1 s,?_⟩
  rintro _ (h|h)
  · exact (min_le_left ..).trans h
  exact (min_le_right ..).trans h.1

/-- The first score giving the target volume, capped at one. -/
def timeTravelLevel (R ε : ℝ) (x : Point d) (s : ℝ) : ℝ := sInf (timeTravelGoals M R ε x s)

theorem timeTravelLevel_le : timeTravelLevel M R ε x s ≤ 1 :=
  csInf_le (timeTravelGoals_below M) (Or.inl le_rfl)

theorem measurable_timeTravelLevel (R ε : ℝ) :
    Measurable (fun p : Point d × ℝ => timeTravelLevel M R ε p.1 p.2) := by
  apply measurable_of_Iio
  intro a
  by_cases ha : 1 < a
  · have he : (fun p : Point d × ℝ => timeTravelLevel M R ε p.1 p.2) ⁻¹' Iio a = univ :=
      eq_univ_of_forall (fun _ => (timeTravelLevel_le M).trans_lt ha)
    rw [he]
    exact MeasurableSet.univ
  have he : (fun p : Point d × ℝ => timeTravelLevel M R ε p.1 p.2) ⁻¹' Iio a =
      ⋃ q : {q : ℚ // (q:ℝ) < a},
        {p : Point d × ℝ | p.2 ≤ q.val ∧ ε ≤ timeTravelStrip M R p.1 p.2 q.val} := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,ht,hta⟩ := exists_lt_of_csInf_lt
        (show (timeTravelGoals M R ε p.1 p.2).Nonempty from ⟨1,Or.inl le_rfl⟩)
        (show sInf (timeTravelGoals M R ε p.1 p.2) < a from hp)
      obtain ⟨q,hq,hqa⟩ := exists_rat_btwn hta
      rcases ht with ht|ht
      · exact (ha (ht.trans_lt hta)).elim
      exact mem_iUnion.mpr ⟨⟨q,hqa⟩,ht.1.trans hq.le,ht.2.trans
        (timeTravelStrip_mono M R p.1 p.2 hq.le)⟩
    intro hp
    obtain ⟨q,hq⟩ := mem_iUnion.mp hp
    exact (csInf_le (timeTravelGoals_below M) (Or.inr hq)).trans_lt q.property
  rw [he]
  exact MeasurableSet.iUnion fun q => (measurableSet_le measurable_snd measurable_const).inter
    (measurableSet_le measurable_const (measurable_timeTravelStrip M R q.val))

theorem timeTravelLevel_spec (hε : 0 < ε)
    (hstrip : ε ≤ timeTravelStrip M R x s 1) :
    let q := timeTravelLevel M R ε x s
    s < q ∧ q ≤ 1 ∧ timeTravelStrip M R x s q = ε := by
  intro q
  have hcont := continuous_timeTravelStrip M R x s
  have hz (t : ℝ) (ht : t ≤ s) : timeTravelStrip M R x s t = 0 := by
    have he : {y | s ≤ M.likelihood y ∧ M.likelihood y < t} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => (ht.trans hy.1).not_gt hy.2
    simp [timeTravelStrip,he]
  have hc : IsClosed (timeTravelGoals M R ε x s) := isClosed_Ici.union
    (isClosed_Ici.inter (isClosed_le continuous_const hcont))
  have hq : q ∈ timeTravelGoals M R ε x s :=
    hc.csInf_mem ⟨1,Or.inl le_rfl⟩ (timeTravelGoals_below M)
  have hq' : ε ≤ timeTravelStrip M R x s q := by
    rcases hq with h|h
    · exact hstrip.trans (timeTravelStrip_mono M R x s h)
    exact h.2
  have hsq : s < q := lt_of_not_ge fun h => hε.not_ge (hq'.trans_eq (hz q h))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hsq.le hcont.continuousOn
    (show ε ∈ Icc (timeTravelStrip M R x s s) (timeTravelStrip M R x s q) from
      ⟨(hz s le_rfl).trans_le hε.le,hq'⟩)
  have hqt : q ≤ t := csInf_le (timeTravelGoals_below M) (Or.inr ⟨ht.1,he.ge⟩)
  exact ⟨hsq,timeTravelLevel_le M,by rw [hqt.antisymm ht.2,he]⟩

end ParticleReview.Shrinking
