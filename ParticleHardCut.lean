module

public import ParticleHardSeparation
public import ParticleMenuBand

/-! # Strict rank tests for the hard ellipsoid on the curved band

Away from the seed only the accepted part of the proposal contributes.
Its density against the square prior permits the use of the almost sure
rank description even for a fixed seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
open CurvedRidge

theorem move_cut_of_subset (p : Gate.Shape) {a : ℝ × ℝ} {u w : ℝ} (hu : 0 < u)
    (hw : r (bandTime u) ≤ w) {V : Set (ℝ × ℝ)} (hv : MeasurableSet V)
    (hV : V ⊆ band u) (ha : a ∉ V) :
    move p a (V ∩ {b | RandomRank.scoreRank prior score b < w}) = move p a V := by
  let S := {b | RandomRank.scoreRank prior score b < w}
  have hm : MeasurableSet S :=
    measurableSet_lt (RandomRank.measurable_scoreRank prior measurable_score) measurable_const
  have he : V ∩ S =ᵐ[prior] V := by
    filter_upwards [native_cut hu] with b hb
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,(hb.mpr (hV h)).trans_le hw⟩⟩
  have hn : a ∉ V ∩ S := fun h => ha h.1
  rw [move,Gate.kernel_apply_set _ _ _ _ (hv.inter hm),Gate.kernel_apply_set _ _ _ _ hv,
    indicator_of_notMem hn,indicator_of_notMem ha,Kernel.const_apply,
    Measure.restrict_congr_set he]

/-- A seed outside the tested open set may be arbitrary. -/
theorem move_cut (p : Gate.Shape) {a : ℝ × ℝ} {w : ℝ}
    (hw : r (bandTime (3/8)) ≤ w) {V : Set (ℝ × ℝ)} (hv : IsOpen V)
    (hV : V ⊆ band (3/8)) (ha : a ∉ V) :
    move p a (V ∩ {b | RandomRank.scoreRank prior score b < w}) = move p a V :=
  move_cut_of_subset p (by norm_num) hw hv.measurableSet hV ha

theorem outer_mass_bound :
    1/4 ≤ prior.real {c | r (bandTime (3/8)) ≤ RandomRank.scoreRank prior score c} := by
  have he : {c | r (bandTime (3/8)) ≤ RandomRank.scoreRank prior score c}
      =ᵐ[prior] (band (3/8))ᶜ := by
    filter_upwards [native_cut (w := 3/8) (by norm_num)] with c hc
    apply propext
    rw [mem_compl_iff,← hc,not_lt]
  rw [measureReal_congr he,measureReal_compl (measurableSet_band _),
    show prior.real univ = 1 by simp [Measure.real]]
  linarith only [(prior_real_band (w := 3/8) (by norm_num) (by norm_num)).2]

theorem outer_mass :
    0 < prior {c | r (bandTime (3/8)) ≤ RandomRank.scoreRank prior score c} :=
  (ENNReal.toReal_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) outer_mass_bound)).1

/-- The smaller box lies inside the 1/8 band. Its rank bound holds
pointwise by monotonicity and the two band mass estimates. -/
theorem core_rank {b : ℝ × ℝ} (hb : b ∈ Ioo (0:ℝ) (1/16) ×ˢ Ioo (0:ℝ) (1/16)) :
    RandomRank.scoreRank prior score b < r (bandTime (3/8)) := by
  have hx : b.1 ∈ Ioo (0:ℝ) (1/16) := hb.1
  have hy : b.2 ∈ Ioo (0:ℝ) (1/16) := hb.2
  have h : b ∈ band (1/8) := by
    rw [mem_band,abs_lt]
    constructor
    · linarith only [hy.1,pow_le_pow_left₀ hx.1.le hx.2.le 2]
    · linarith only [hy.2,sq_nonneg b.1]
  rw [← cut_band] at h
  have he := RandomRank.above_antitone prior score (show 1 + Real.exp (-(64*(1/8))) ≤
    score b from le_of_lt h)
  rw [RandomRank.scoreRank,mass_bandTime (by norm_num)]
  refine he.trans_lt ?_
  rw [RandomRank.above,cut_band]
  linarith only [(prior_real_band (w := 1/8) (by norm_num) (by norm_num)).2,
    (prior_real_band (w := 3/8) (by norm_num) (by norm_num)).1]

theorem core_rank_ae :
    ∀ᵐ b ∂prior, b ∈ Ioo (0:ℝ) (1/16) ×ˢ Ioo (0:ℝ) (1/16) →
      RandomRank.scoreRank prior score b < r (bandTime (3/8)) :=
  ae_of_all _ fun _ => core_rank

end ParticleReview.Hard
