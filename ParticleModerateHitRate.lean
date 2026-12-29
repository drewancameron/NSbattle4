module

public import ParticleModerateRate

/-! # Exponential equivalence and set bounds for scalar moderate deviations

All comparisons use inclusions and subadditivity for outer probabilities.
An open interval around a single interior point gives the lower bound.
A rate bound over the set itself suffices for the upper bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace ParticleReview.Moderate.MDP

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} {h : ℕ → ℝ} {X Y : ∀ n, Ω n → ℝ} {V : ℝ}

theorem neg (hx : MDP μ h X V) : MDP μ h (fun n ω => -X n ω) V := by
  refine ⟨hx.pos, ?_, ?_⟩
  · intro x hx' r hr
    simpa only [abs_neg] using hx.upper x hx' r hr
  · intro x δ hδ r hr
    have hl := hx.lower (-x) δ hδ r (by simpa only [neg_sq] using hr)
    simpa only [neg_mul, sub_neg_eq_add, neg_sub_left, abs_neg, add_comm] using hl

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem congr (hx : MDP μ h X V) (hh : Scale h) (he : Equivalent μ h Y X) :
    MDP μ h Y V := by
  have hV := hx.pos
  refine ⟨hV, ?_, ?_⟩
  · intro x hpos r hr
    have hs : ∀ᶠ y in 𝓝[<] x, 0 < y ∧ y < x ∧ r < y^2/(2*V) := by
      have hc : Continuous (fun y : ℝ => y^2/(2*V)) := by fun_prop
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos),
        (hc.continuousWithinAt (s := Iio x) (x := x)).tendsto.eventually_const_lt hr]
        with y hy h0 hd
      exact ⟨h0,hy,hd⟩
    obtain ⟨y,hy,hyx,hr'⟩ := hs.exists
    obtain ⟨s,hlo,hhi⟩ := exists_between (max_lt hr' (by positivity))
    obtain ⟨hrs,hsp⟩ := max_lt_iff.mp hlo
    filter_upwards [hx.upper y hy s hhi,he _ (sub_pos.mpr hyx) s hsp,
      hh.absorb (neg_lt_neg hrs) 2] with n hn hm ha
    rw [two_mul] at ha
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add hn hm).trans ha))
    intro ω hω
    simp only [mem_union,mem_ofPred_eq] at *
    by_contra! hu
    linarith only [hω,hu.1,hu.2,abs_sub_abs_le_abs_sub (Y n ω) (X n ω)]
  · intro x δ hδ r hr
    obtain ⟨s,hlo,hhi⟩ := exists_between hr
    have hrp : 0 < r := lt_of_le_of_lt (by positivity) hr
    filter_upwards [hx.lower x _ (half_pos hδ) s hlo,he _ (half_pos hδ) r hrp,
      hh.absorb (neg_lt_neg hhi) 2] with n hn hm ha
    have hs : {ω | |X n ω - x * h n| < δ/2 * h n} ⊆
        {ω | |Y n ω - x * h n| < δ * h n} ∪ {ω | δ/2 * h n ≤ |Y n ω - X n ω|} := by
      intro ω hω
      simp only [mem_union,mem_ofPred_eq] at *
      by_contra! hu
      linarith only [hu.1,hu.2,hω,abs_sub_le (Y n ω) (X n ω) (x*h n)]
    have hu := (ha.trans hn).trans ((measureReal_mono hs).trans (measureReal_union_le _ _))
    linarith only [hu,hm]

theorem lower_set (hx : MDP μ h X V) (hh : Scale h) (E : Set ℝ)
    (x : ℝ) (hxE : x ∈ interior E) (r : ℝ) (hr : x^2/(2*V) < r) :
    ∀ᶠ n in atTop, exp (-r*h n^2) ≤ (μ n).real {ω | X n ω / h n ∈ E} := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxE)
  filter_upwards [hx.lower x δ hδ r hr, hh.pos] with n hn hp
  refine hn.trans (measureReal_mono ?_)
  intro ω hω
  apply he
  rw [Metric.mem_ball,Real.dist_eq,div_sub' hp.ne',mul_comm (h n) x,abs_div,abs_of_pos hp]
  exact (div_lt_iff₀ hp).mpr hω

theorem upper_set (hx : MDP μ h X V) (hh : Scale h) (E : Set ℝ)
    (R : ℝ) (hR : ∀ x ∈ E, R ≤ x^2/(2*V)) (r : ℝ) (hr : r < R) :
    ∀ᶠ n in atTop, (μ n).real {ω | X n ω / h n ∈ E} ≤ exp (-r*h n^2) := by
  by_cases hp : 0 < R
  · have hV := hx.pos
    let t := sqrt (R * (2*V))
    have ht : 0 < t := by unfold t; positivity
    have hrate : t^2/(2*V) = R := by
      unfold t
      rw [Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ (by positivity)]
    filter_upwards [hx.upper t ht r (hr.trans_eq hrate.symm), hh.pos] with n hn hpos
    refine (measureReal_mono ?_).trans hn
    intro ω hω
    have hb : t ≤ |X n ω / h n| := by
      apply Real.sqrt_le_iff.mpr
      rw [sq_abs]
      exact ⟨abs_nonneg _, (le_div_iff₀ (by positivity)).mp (hR _ hω)⟩
    rw [abs_div,abs_of_pos hpos] at hb
    exact (le_div_iff₀ hpos).mp hb
  · have : 0 < -r := neg_pos.mpr (hr.trans_le (le_of_not_gt hp))
    filter_upwards with n
    exact measureReal_le_one.trans (Real.one_le_exp_iff.mpr (by positivity))

end ParticleReview.Moderate.MDP
