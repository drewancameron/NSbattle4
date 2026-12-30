module

public import Challenge

/-! # A curved thin ridge under the uniform prior on the unit square

The score is `1 + exp (-64 |y - x²|)` on the whole plane. It is continuous,
lies in `(1, 2]` and attains two exactly on the parabola `y = x²`. Each strict
cut at a level in `(1, 2)` is the open band `|y - x²| < w` around the parabola.
The band is connected, its part in the open unit square is not convex for
`w ≤ 9/64`, and its prior mass lies between `w` and `2w` for `0 ≤ w ≤ 1`.

Every level set meets every vertical line in at most two points, so the score
law under the prior has no atoms. Together with `measurable_score` this is the
input of `ParticleReview.Conull.exists_scoreEncoding`. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.CurvedRidge

/-- The uniform prior on the open unit square. -/
def prior : Measure (ℝ × ℝ) := unitDraw.prod unitDraw

instance : IsProbabilityMeasure prior := by unfold prior; infer_instance

def score (p : ℝ × ℝ) : ℝ := 1 + Real.exp (-(64 * |p.2 - p.1^2|))

theorem continuous_score : Continuous score := by unfold score; fun_prop

theorem measurable_score : Measurable score := continuous_score.measurable

theorem one_lt_score (p : ℝ × ℝ) : 1 < score p := lt_add_of_pos_right _ (Real.exp_pos _)

theorem score_pos (p : ℝ × ℝ) : 0 < score p := zero_lt_one.trans (one_lt_score p)

theorem score_le (p : ℝ × ℝ) : score p ≤ 2 := by
  have h : Real.exp (-(64 * |p.2 - p.1^2|)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (abs_nonneg _)))
  unfold score
  linarith

theorem score_bound : ∃ C : ℝ, ∀ p, |score p| ≤ C :=
  ⟨2, fun p => by rw [abs_of_pos (score_pos p)]; exact score_le p⟩

theorem score_memLp (q : ENNReal) : MemLp score q prior :=
  MemLp.of_bound measurable_score.aestronglyMeasurable 2 (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs, abs_of_pos (score_pos p)]; exact score_le p)

/-- The maximum is attained exactly on the parabola. -/
theorem score_eq_two_iff (p : ℝ × ℝ) : score p = 2 ↔ p.2 = p.1^2 := by
  unfold score
  constructor
  · intro h
    have he : Real.exp (-(64 * |p.2 - p.1^2|)) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at he
    have ha : |p.2 - p.1^2| = 0 := by linarith
    linarith [abs_eq_zero.mp ha]
  · intro h
    rw [h, sub_self, abs_zero, mul_zero, neg_zero, Real.exp_zero]
    norm_num

theorem score_lt_two {p : ℝ × ℝ} (h : p.2 ≠ p.1^2) : score p < 2 :=
  lt_of_le_of_ne (score_le p) fun he => h ((score_eq_two_iff p).mp he)

/-- The open band of vertical half-width `w` around the parabola. -/
def band (w : ℝ) : Set (ℝ × ℝ) := {p | |p.2 - p.1^2| < w}

theorem mem_band {w : ℝ} {p : ℝ × ℝ} : p ∈ band w ↔ |p.2 - p.1^2| < w := Iff.rfl

theorem measurableSet_band (w : ℝ) : MeasurableSet (band w) :=
  measurableSet_lt (show Continuous fun p : ℝ × ℝ => |p.2 - p.1^2| by fun_prop).measurable
    measurable_const

/-- The strict cut at the score of vertical offset `w` is the band of half-width `w`. -/
theorem cut_band (w : ℝ) : {p | 1 + Real.exp (-(64 * w)) < score p} = band w := by
  ext p
  change 1 + Real.exp (-(64 * w)) < 1 + Real.exp (-(64 * |p.2 - p.1^2|)) ↔ |p.2 - p.1^2| < w
  rw [add_lt_add_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]
  constructor <;> intro h <;> linarith

/-- Every strict cut above level one is a band. -/
theorem cut_level {c : ℝ} (hc : 1 < c) :
    {p | c < score p} = band (-Real.log (c-1) / 64) := by
  have h : 1 + Real.exp (-(64 * (-Real.log (c-1) / 64))) = c := by
    rw [show -(64 * (-Real.log (c-1) / 64)) = Real.log (c-1) by ring,
      Real.exp_log (sub_pos.mpr hc)]
    ring
  rw [← cut_band, h]

theorem cut_low {c : ℝ} (hc : c ≤ 1) : {p | c < score p} = univ :=
  eq_univ_of_forall fun p => hc.trans_lt (one_lt_score p)

theorem cut_high {c : ℝ} (hc : 2 ≤ c) : {p | c < score p} = ∅ :=
  eq_empty_of_forall_notMem fun p hp => (lt_of_le_of_lt hc hp).not_ge (score_le p)

theorem section_band (w x : ℝ) : Prod.mk x ⁻¹' band w = Ioo (x^2 - w) (x^2 + w) := by
  ext y
  change |y - x^2| < w ↔ _
  rw [abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A level set meets each vertical line in at most two points. -/
theorem finite_section (c x : ℝ) : {y | score (x, y) = c}.Finite := by
  refine (show ({x^2 - Real.log (c-1) / 64, x^2 + Real.log (c-1) / 64} : Set ℝ).Finite
    by simp).subset ?_
  intro y hy
  have hy' : 1 + Real.exp (-(64 * |y - x^2|)) = c := hy
  have h : Real.log (c-1) = -(64 * |y - x^2|) := by
    rw [← hy', add_sub_cancel_left, Real.log_exp]
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases abs_cases (y - x^2) with ⟨he, -⟩ | ⟨he, -⟩
  · left
    rw [he] at h
    linarith
  · right
    rw [he] at h
    linarith

private theorem unitDraw_null {S : Set ℝ} (h : volume S = 0) : unitDraw S = 0 := by
  rw [unitDraw]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self h

/-- The score law has no atoms: by Fubini, each level set is null because all
of its vertical sections are finite. -/
instance atomless : NullSingletonClass (prior.map score) where
  measure_singleton c := by
    have hs : MeasurableSet (score ⁻¹' {c}) := measurable_score (measurableSet_singleton c)
    rw [Measure.map_apply measurable_score (measurableSet_singleton c), prior,
      Measure.measure_prod_null hs]
    exact Filter.Eventually.of_forall fun x =>
      unitDraw_null ((finite_section c x).measure_zero volume)

theorem prior_band_le (w : ℝ) : prior (band w) ≤ ENNReal.ofReal (2 * w) := by
  rw [prior, Measure.prod_apply (measurableSet_band w)]
  calc ∫⁻ x, unitDraw (Prod.mk x ⁻¹' band w) ∂unitDraw
      ≤ ∫⁻ _, ENNReal.ofReal (2 * w) ∂unitDraw := by
        refine lintegral_mono fun x => ?_
        rw [section_band, unitDraw]
        refine (Measure.le_iff'.mp Measure.restrict_le_self _).trans (le_of_eq ?_)
        rw [Real.volume_Ioo]
        congr 1
        ring
    _ = ENNReal.ofReal (2 * w) := by rw [lintegral_const, measure_univ, mul_one]

theorem le_prior_band {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    ENNReal.ofReal w ≤ prior (band w) := by
  rw [prior, Measure.prod_apply (measurableSet_band w)]
  calc ENNReal.ofReal w = ∫⁻ _, ENNReal.ofReal w ∂unitDraw := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, unitDraw (Prod.mk x ⁻¹' band w) ∂unitDraw := by
        refine lintegral_mono_ae ?_
        have hi : ∀ᵐ x ∂unitDraw, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
        filter_upwards [hi] with x hx
        rw [section_band, unitDraw, Measure.restrict_apply' measurableSet_Ioo, Ioo_inter_Ioo,
          Real.volume_Ioo]
        apply ENNReal.ofReal_le_ofReal
        have h2 : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
        rw [le_sub_iff_add_le, le_min_iff]
        rcases max_cases (x^2 - w) 0 with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] <;>
          constructor <;> linarith [sq_nonneg x]

/-- A band of half-width `w` has prior mass of exact order `w`. In particular
every strict cut below the maximum has positive mass. -/
theorem prior_real_band {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    w ≤ prior.real (band w) ∧ prior.real (band w) ≤ 2 * w := by
  rw [measureReal_def]
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (le_prior_band h0 h1),
    ENNReal.toReal_le_of_le_ofReal (by linarith) (prior_band_le w)⟩

theorem prior_band_pos {w : ℝ} (hw : 0 < w) : 0 < prior (band w) := by
  have hm : band (min w 1) ⊆ band w := fun p hp =>
    mem_band.mpr (lt_of_lt_of_le (mem_band.mp hp) (min_le_left _ _))
  exact (ENNReal.ofReal_pos.mpr (lt_min hw one_pos)).trans_le
    ((le_prior_band (lt_min hw one_pos).le (min_le_right _ _)).trans (measure_mono hm))

/-- The band is the continuous image of a strip. -/
theorem isConnected_band {w : ℝ} (hw : 0 < w) : IsConnected (band w) := by
  have he : band w = (fun q : ℝ × ℝ => (q.1, q.1^2 + q.2)) '' (univ ×ˢ Ioo (-w) w) := by
    ext p
    constructor
    · intro hp
      rw [mem_band, abs_lt] at hp
      exact ⟨(p.1, p.2 - p.1^2), ⟨mem_univ _, hp⟩, Prod.ext rfl (by simp)⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      change |q.1^2 + q.2 - q.1^2| < w
      rw [add_sub_cancel_left, abs_lt]
      exact hq
  rw [he]
  exact (isConnected_univ.prod (isConnected_Ioo (by linarith))).image _
    (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, q.1^2 + q.2)).continuousOn

/-- The part of a thin band inside the open unit square is curved: the
midpoint of two of its points on the parabola lies outside it. -/
theorem not_convex_band {w : ℝ} (hw : 0 < w) (hw' : w ≤ 9/64) :
    ¬ Convex ℝ (band w ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1)) := by
  intro h
  have hx : ((1/8, 1/64) : ℝ × ℝ) ∈ band w ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    refine ⟨?_, ?_⟩
    · rw [mem_band]
      norm_num
      exact hw
    · constructor <;> constructor <;> norm_num
  have hy : ((7/8, 49/64) : ℝ × ℝ) ∈ band w ∩ (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    refine ⟨?_, ?_⟩
    · rw [mem_band]
      norm_num
      exact hw
    · constructor <;> constructor <;> norm_num
  have hm := (h hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).1
  rw [mem_band, abs_lt] at hm
  norm_num at hm
  linarith [hm.2]

end ParticleReview.CurvedRidge
