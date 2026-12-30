module

public import ParticleMenuCrossing
public import ParticleMenuSwitch
public import ParticleCurvedRidge
public import ParticleTwinPeaksCuts

/-! # A menu switch controlled by occupancy of a curved band

The feature records membership in the band of half-width 1/8. Its
variance on each fluid cut is the Bernoulli variance for the fraction
of that cut lying inside the band. This gives an explicit threshold
15/256 and just one exceptional decision time. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.CurvedRidge
open Menu

/-- The physical time at which the deterministic cut reaches this band. -/
def bandTime (w : ℝ) := -Real.log (prior.real (band w))

variable {w : ℝ}

theorem band_mass_mem (hw : 0 < w) (hu : w < 1/2) :
    prior.real (band w) ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hl,hr⟩ := prior_real_band hw.le (by linarith)
  exact ⟨hw.trans_le hl,hr.trans_lt (by linarith)⟩

theorem native_time_pos (hw : 0 < w) (hu : w < 1/2) : 0 < bandTime w :=
  neg_pos.mpr (Real.log_neg (band_mass_mem hw hu).1 (band_mass_mem hw hu).2)

theorem mass_bandTime (hw : 0 < w) : r (bandTime w) = prior.real (band w) := by
  have hm : 0 < prior.real (band w) :=
    ENNReal.toReal_pos (prior_band_pos hw).ne' (measure_ne_top _ _)
  rw [r, bandTime, neg_neg, Real.exp_log hm]

theorem ae_rank_band (w : ℝ) :
    {p | RandomRank.scoreRank prior score p < prior.real (band w)} =ᵐ[prior] band w := by
  let c := 1 + Real.exp (-(64 * w))
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hn : ∀ᵐ p ∂prior, RandomRank.scoreRank prior score p ≠ RandomRank.above prior score c :=
    (RandomRank.scoreRank_preserving prior measurable_score).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ RandomRank.above prior score c from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  rw [← cut_band w]
  filter_upwards [hn] with p hp
  apply propext
  change RandomRank.above prior score (score p) < RandomRank.above prior score c ↔ c < score p
  exact ⟨fun he => lt_of_not_ge fun h => he.not_ge (RandomRank.above_antitone _ _ h),
    fun he => lt_of_le_of_ne (RandomRank.above_antitone _ _ he.le) hp⟩

theorem native_cut (hw : 0 < w) :
    ∀ᵐ p ∂prior, RandomRank.scoreRank prior score p < r (bandTime w) ↔ p ∈ band w := by
  rw [mass_bandTime hw]
  filter_upwards [ae_rank_band w] with p hp
  exact Iff.of_eq hp

variable {d : ℕ} {M : Model d} {ι : Type}
  {K : ι → Fin M.T → Kernel (ℝ × ℝ) (ℝ × ℝ)}
  (D : Menu.Lift M prior (RandomRank.scoreRank prior score) K)

include D in
/-- Each prescribed half-width below 1/2 gives a positive tolerance for
a strict hit at that fluid cut. -/
theorem native_crossing (hw : 0 < w) (hu : w < 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ Menu.gapCentre prior (RandomRank.scoreRank prior score) score δ
      (bandTime w) = 0 := by
  let g : PositivePayoff d :=
    { value := score ∘ D.encode
      measurable := measurable_score.comp D.measurable_encode
      pos := fun p => score_pos (D.encode p)
      bound := 2
      bounded := fun p => (abs_of_pos (score_pos (D.encode p))).trans_le (score_le _) }
  obtain ⟨δ,hδ,_,hgap⟩ := g.crossing_at_mass M (band_mass_mem hw hu).1 (band_mass_mem hw hu).2
  refine ⟨δ,hδ,?_⟩
  rw [← D.gap_eq (RandomRank.measurable_scoreRank prior measurable_score) measurable_score]
  exact hgap

/-- Membership in a fixed nonconvex band within the square. -/
def feature : ℝ × ℝ → ℝ := (band (1/8)).indicator 1

theorem measurable_feature : Measurable feature :=
  measurable_one.indicator (measurableSet_band _)

theorem abs_feature_le (p : ℝ × ℝ) : |feature p| ≤ 1 := by
  unfold feature Set.indicator; split <;> simp

theorem feature_sq : (fun p => feature p ^ 2) = feature := by
  ext p
  unfold feature Set.indicator; split <;> simp

def featureMass : ℝ := prior.real (band (1/8))

theorem featureMass_bounds : 1/8 ≤ featureMass ∧ featureMass ≤ 1/4 := by
  simpa only [featureMass, show (2:ℝ)*(1/8) = 1/4 by norm_num] using
    prior_real_band (w := 1/8) (by norm_num) (by norm_num)

theorem cutMean_eq {s : ℝ} (hs : 0 ≤ s) :
    cutMean prior (RandomRank.scoreRank prior score) feature s =
      min (featureMass / r s) 1 := by
  have hr : 0 < r s := Real.exp_pos _
  have hm : prior.real {p | RandomRank.scoreRank prior score p < r s} = r s :=
    Conull.scoreRank_cut prior measurable_score hr.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  rw [cutMean, feature, integral_indicator_one (measurableSet_band _),
    measureReal_restrict_apply (measurableSet_band _)]
  rcases le_total featureMass (r s) with h | h
  · rw [min_eq_left ((div_le_one hr).mpr h)]
    have he : band (1/8) ∩ {p | RandomRank.scoreRank prior score p < r s} =ᵐ[prior] band (1/8) := by
      filter_upwards [ae_rank_band (1/8)] with p hp
      apply propext
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, lt_of_lt_of_le ((Iff.of_eq hp).mpr hx) h⟩⟩
    rw [measureReal_congr he]
    rfl
  · rw [min_eq_right ((one_le_div hr).mpr h)]
    have he : band (1/8) ∩ {p | RandomRank.scoreRank prior score p < r s} =ᵐ[prior]
        {p | RandomRank.scoreRank prior score p < r s} := by
      filter_upwards [ae_rank_band (1/8)] with p hp
      apply propext
      exact ⟨fun hx => hx.2, fun hx => ⟨(Iff.of_eq hp).mp (lt_of_lt_of_le hx h), hx⟩⟩
    rw [measureReal_congr he,hm,div_self hr.ne']

theorem spread_eq {s : ℝ} (hs : 0 ≤ s) :
    spreadAt prior (RandomRank.scoreRank prior score) feature s =
      min (featureMass / r s) 1 - min (featureMass / r s) 1 ^ 2 := by
  rw [spreadAt, feature_sq, cutMean_eq hs]

theorem spread_zero :
    1/16 < spreadAt prior (RandomRank.scoreRank prior score) feature 0 := by
  rw [spread_eq le_rfl, r, neg_zero, Real.exp_zero, div_one,
    min_eq_left (featureMass_bounds.2.trans (by norm_num))]
  nlinarith [featureMass_bounds.1,featureMass_bounds.2]

theorem prior_variance :
    1/16 < (∫ p, feature p ^ 2 ∂prior) - (∫ p, feature p ∂prior) ^ 2 := by
  rw [feature_sq, feature, integral_indicator_one (measurableSet_band _)]
  have h := spread_zero
  rw [spread_eq le_rfl, r, neg_zero, Real.exp_zero, div_one,
    min_eq_left (featureMass_bounds.2.trans (by norm_num))] at h
  exact h

theorem spread_band {s : ℝ} (hs : bandTime (1/8) ≤ s) :
    spreadAt prior (RandomRank.scoreRank prior score) feature s = 0 := by
  have hr : r s ≤ featureMass := by
    rw [featureMass, ← mass_bandTime (by norm_num)]
    exact Real.exp_le_exp.mpr (neg_le_neg hs)
  rw [spread_eq ((native_time_pos (by norm_num) (by norm_num)).le.trans hs),
    min_eq_right ((one_le_div (show 0 < r s from Real.exp_pos _)).mpr hr)]
  norm_num

/-- The time when the fraction of particles in the band reaches 15/16. -/
def switchTime := Real.log ((15/16) / featureMass)

theorem switchTime_mem : switchTime ∈ Ioo 0 (bandTime (1/8)) := by
  have hp : 0 < featureMass := lt_of_lt_of_le (by norm_num) featureMass_bounds.1
  constructor
  · exact Real.log_pos ((one_lt_div hp).mpr (featureMass_bounds.2.trans_lt (by norm_num)))
  · change Real.log ((15/16) / featureMass) < -Real.log featureMass
    rw [← Real.log_inv, ← one_div featureMass]
    exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_right (by norm_num) hp)

/-- The threshold is attained just once. The lower root 1/16 lies
strictly below the initial band mass. -/
theorem spread_threshold {s : ℝ} (hs : 0 ≤ s) :
    (15/256 < spreadAt prior (RandomRank.scoreRank prior score) feature s ↔ s < switchTime) ∧
    (spreadAt prior (RandomRank.scoreRank prior score) feature s = 15/256 ↔ s = switchTime) := by
  have hp : 0 < featureMass := lt_of_lt_of_le (by norm_num) featureMass_bounds.1
  let u := fun t => featureMass * Real.exp t
  have hmono : StrictMono u := fun _ _ h =>
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hp
  have ht : u switchTime = 15/16 := by
    rw [show u switchTime = featureMass * Real.exp switchTime by rfl, switchTime,
      Real.exp_log (by positivity)]
    field_simp
  have hl : 1/16 < min (u s) 1 := by
    refine lt_min (lt_of_lt_of_le ?_ (hmono.monotone hs)) (by norm_num)
    simp only [u, Real.exp_zero, mul_one]
    exact lt_of_lt_of_le (by norm_num) featureMass_bounds.1
  have hlt : min (u s) 1 < 15/16 ↔ s < switchTime := by
    rw [min_lt_iff, or_iff_left (by norm_num), ← ht, hmono.lt_iff_lt]
  have heq : min (u s) 1 = 15/16 ↔ s = switchTime := by
    rcases le_total (u s) 1 with h|h
    · rw [min_eq_left h, ← ht, hmono.injective.eq_iff]
    · rw [min_eq_right h]
      exact iff_of_false (by norm_num) (fun he => by rw [he,ht] at h; norm_num at h)
  rw [spread_eq hs, show featureMass / r s = u s by rw [r, Real.exp_neg, div_inv_eq_mul]]
  rw [← hlt, ← heq]
  generalize min (u s) 1 = x at *
  have hf : x - x ^ 2 - 15/256 = (x - 1/16) * (15/16 - x) := by ring
  rw [← sub_pos, ← sub_eq_zero, hf, mul_pos_iff_of_pos_left (sub_pos.mpr hl),
    mul_eq_zero, or_iff_right (sub_pos.mpr hl).ne', sub_pos, sub_eq_zero, eq_comm (a := (15:ℝ)/16)]
  simp

variable {L : Bool → Fin M.T → Kernel (ℝ × ℝ) (ℝ × ℝ)}
  (F : Menu.Lift M prior (RandomRank.scoreRank prior score) L)

theorem switchClock_iff {s : ℝ} (hs : 0 ≤ s) :
    F.switchClock feature (15/256) s = true ↔ s < switchTime := by
  rw [Menu.Lift.switchClock, F.fluidSpread_eq measurable_feature, gate_eq_true]
  exact (spread_threshold hs).1

theorem switch_ae_ne :
    ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), fluidSpread M (feature ∘ F.encode) s ≠ 15/256 := by
  have he : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ switchTime :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae he] with s hs hn
  rw [F.fluidSpread_eq measurable_feature]
  exact fun h => hn ((spread_threshold (le_of_lt hs)).2.mp h)

theorem switch_intervals :
    ∃ η > 0, η < bandTime (1/8) / 2 ∧
      (∀ s ∈ Icc 0 η, F.switchClock feature (15/256) s = true) ∧
      (∀ s ∈ Icc (bandTime (1/8) - η) (bandTime (1/8)), F.switchClock feature (15/256) s = false) := by
  obtain ⟨η,hη,hη'⟩ := exists_between
    (lt_min switchTime_mem.1 (sub_pos.mpr switchTime_mem.2))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hη'
  refine ⟨η,hη,by linarith,fun s hs => (switchClock_iff F hs.1).mpr (hs.2.trans_lt h₁),?_⟩
  rintro s ⟨hs,_⟩
  have ht : switchTime < s := by linarith
  exact Bool.eq_false_iff.mpr (fun h =>
    ht.not_ge ((switchClock_iff F (switchTime_mem.1.trans ht).le).mp h).le)

theorem switch_threshold :
    ∃ b ∈ Ioo (0:ℝ) (1/16),
      (∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), fluidSpread M (feature ∘ F.encode) s ≠ b) ∧
      ∃ η > 0, η < bandTime (1/8) / 2 ∧
        (∀ s ∈ Icc 0 η, F.switchClock feature b s = true) ∧
        (∀ s ∈ Icc (bandTime (1/8) - η) (bandTime (1/8)), F.switchClock feature b s = false) :=
  ⟨15/256, by norm_num,switch_ae_ne F,switch_intervals F⟩

end ParticleReview.CurvedRidge
