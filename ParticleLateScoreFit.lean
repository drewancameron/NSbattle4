module

public import ParticleLateScoreTail
public import ParticleHorizonTailG3

/-! # G3 variance consistency at moving observation indices

Compare with a fixed integer horizon chosen using the tolerance for
variance estimation. A small score difference and bounded comparison
fit control the observed variance even at an uncapped index. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f : Point d → ℝ} {B V : ℝ}

private theorem squares_bound (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    |x*x-y*y| ≤ (1+1/r)*(x-y)^2 + r*(y*y) := by
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [sq_nonneg (x-y+r*y),mul_nonneg hr.le (sq_nonneg (x-y))]
  · field_simp
    nlinarith only [sq_nonneg (x-y-r*y)]

theorem lateCov_sub_bound (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j k : ℕ) {r : ℝ} (hr : 0 < r) :
    |lateCov S f f n ω j j - lateCov S f f n ω k k| ≤
      (1+1/r) * scoreGap S f n ω j k + r * lateCov S f f n ω k k := by
  have hN : 0 < population n := by unfold population; positivity
  unfold lateCov scoreGap
  rw [← sub_div,abs_div,abs_of_pos hN,← mul_div_assoc,← mul_div_assoc,← add_div,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hN.le
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun _ _ => squares_bound _ _ hr)

private theorem lateCov_fixed (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |lateCov S f f n ω (completed n l) (completed n l) -
        scheduledTotalVariance S l f|}) atTop (𝓝 0) := by
  have hp := g3Covariance_pair S hrev (Nat.cast_nonneg (α := ℝ) l) .total .total hf hf bf bf
  have hh := hp.rowL2.prob ε hε
  have hl := (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp hh
  rw [ENNReal.toReal_zero] at hl
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hl
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let t : ClockInterval l := ⟨l,Nat.cast_nonneg _,le_rfl⟩
  exact hω.trans ((le_ciSup (hp.1 n ω) (t,t)).trans (le_abs_self _))

/-- The only large-time input is convergence of the deterministic variance
along the integers. The selected index may be chosen using the full row. -/
theorem lateCov_moving (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance S (l:ℝ) f) atTop (𝓝 V))
    {J : ∀ n, Noise M.toSamplerData n → ℕ}
    (hJ : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |lateCov S f f n ω (J n ω) (J n ω) - V|}) atTop (𝓝 0) := by
  let A n := {ω | ε ≤ |lateCov S f f n ω (J n ω) (J n ω) - V|}
  have h : Tendsto (fun n => (runLaw M.toSamplerData n).real (A n)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
      hx.trans_le measureReal_nonneg,?_⟩
    intro η hη
    let D := |V| + 2
    have hD : 0 < D := by unfold D; positivity
    let r := (ε/4) / D
    have hr : 0 < r := by unfold r; positivity
    let z := (ε/4) / (1+1/r)
    have hz : 0 < z := by unfold z; positivity
    let u := min 1 (ε/4)
    have hu : 0 < u := lt_min one_pos (by positivity)
    obtain ⟨l,hl,ht⟩ := ((Metric.tendsto_nhds.mp hv u hu).and
      ((scoreTail_tendsto B z).eventually_lt_const (half_pos hη))).exists
    rw [Real.dist_eq] at hl
    filter_upwards [eventually_ge_atTop 15,hJ l,
      (lateCov_fixed S hrev hf bf l hu).eventually_lt_const (half_pos hη)] with n hn hj hfix
    have htail := (scoreGap_tail S bf n hn l hz).trans_lt ht
    refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _))
      ((measureReal_union_le _ _).trans_lt
        ((add_lt_add htail hfix).trans_eq (add_halves η)))
    intro ω hω
    by_cases hgap : z ≤ scoreGap S f n ω (J n ω) (completed n l)
    · exact Or.inl ⟨_,_,hj ω,le_rfl,hgap⟩
    right
    let X := lateCov S f f n ω (J n ω) (J n ω)
    let Y := lateCov S f f n ω (completed n l) (completed n l)
    change ε ≤ |X-V| at hω
    change u ≤ |Y - scheduledTotalVariance S l f|
    by_contra! hy
    have hd := (abs_sub_le Y (scheduledTotalVariance S l f) V).trans_lt (add_lt_add hy hl)
    have hY : Y ≤ D := by
      unfold D
      linarith only [(abs_lt.mp hd).2,show u ≤ 1 from min_le_left ..,le_abs_self V]
    have hx : |X-Y| ≤ ε/4 + ε/4 := by
      apply (lateCov_sub_bound S f n ω (J n ω) (completed n l) hr).trans
      apply add_le_add
      · have hz' : scoreGap S f n ω (J n ω) (completed n l) < z := lt_of_not_ge hgap
        exact ((lt_div_iff₀' (by positivity : 0 < 1+1/r)).mp hz').le
      · exact (mul_le_mul_of_nonneg_left hY hr.le).trans_eq (div_mul_cancel₀ _ hD.ne')
    linarith only [hω,abs_sub_le X Y V,hx,hd,show u ≤ ε/4 from min_le_right ..]
  have hh := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at hh
  exact hh.congr fun _ => ofReal_measureReal

/-- No lower rate on the positive tolerances is needed. -/
theorem lateCov_shrinking (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance S (l:ℝ) f) atTop (𝓝 V))
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      let k := S.stopIndex n ω (δ n)
      ε ≤ |lateCov S f f n ω k k - V|}) atTop (𝓝 0) := by
  apply lateCov_moving S hrev hf bf hv (J := fun n ω => S.stopIndex n ω (δ n)) _ ε hε
  intro l
  filter_upwards [eventually_completed_lt_index S hδ hd (Nat.cast_nonneg (α := ℝ) l)] with n hn
  intro ω
  simpa only [index,PositivePayoff.likelihood_index] using (hn ω).le

end ParticleReview.Shrinking
