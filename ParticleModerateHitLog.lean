module

public import ParticleModerateHitRate

/-! # Log probabilities of moderate deviations on both sides

A lower bound inside the strict right tail and an upper bound outside the
centered interval give the same rate. This handles either inclusion rule
at a boundary atom. Negating the statistic yields the left tail. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace ParticleReview.Moderate.MDP

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {h : ℕ → ℝ} {X : ∀ n, Ω n → ℝ} {V x : ℝ}

/-- The event can contain one or both tails, and can include any subset of
the boundary. The outer probability is eventually strictly positive. -/
theorem log_tail (hx : MDP μ h X V) (hh : Scale h) (hp : 0 < x)
    (E : ∀ n, Set (Ω n)) (hlo : ∀ n, {ω | x * h n < X n ω} ⊆ E n)
    (hhi : ∀ n, E n ⊆ {ω | x * h n ≤ |X n ω|}) :
    (∀ᶠ n in atTop, 0 < (μ n).real (E n)) ∧
    Tendsto (fun n => log ((μ n).real (E n)) / h n^2) atTop (𝓝 (-(x^2/(2*V)))) := by
  let I := x^2/(2*V)
  have hlow (r : ℝ) (hr : I < r) :
      ∀ᶠ n in atTop, exp (-r*h n^2) ≤ (μ n).real (E n) := by
    have hs : ∀ᶠ y in 𝓝[>] x, x < y ∧ y^2/(2*V) < r := by
      have hc : Continuous (fun y : ℝ => y^2/(2*V)) := by fun_prop
      filter_upwards [self_mem_nhdsWithin,
        (hc.continuousWithinAt (s := Ioi x) (x := x)).tendsto.eventually_lt_const hr]
        with y hxy hy
      exact ⟨hxy,hy⟩
    obtain ⟨y,hxy,hy⟩ := hs.exists
    filter_upwards [hx.lower y _ (sub_pos.mpr hxy) r hy] with n hn
    refine hn.trans (measureReal_mono (Subset.trans ?_ (hlo n)))
    intro ω hω
    simp only [mem_ofPred_eq] at *
    linarith only [(abs_lt.mp hω).1]
  have hpos : ∀ᶠ n in atTop, 0 < (μ n).real (E n) := by
    filter_upwards [hlow _ (lt_add_one I)] with n hn
    exact (exp_pos _).trans_le hn
  refine ⟨hpos,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_neg.mp ha)
    filter_upwards [hlow r hr,hh.pos] with n hn ht
    have hl := log_le_log (exp_pos _) hn
    rw [log_exp] at hl
    exact (lt_div_iff₀ (sq_pos_of_pos ht)).mpr
      ((mul_lt_mul_of_pos_right (lt_neg.mpr hr') (sq_pos_of_pos ht)).trans_le hl)
  · intro a ha
    obtain ⟨r,hr,hr'⟩ := exists_between (neg_lt.mp ha)
    filter_upwards [hx.upper x hp r hr',hpos,hh.pos] with n hn hpn ht
    have hu := log_le_log hpn ((measureReal_mono (hhi n)).trans hn)
    rw [log_exp] at hu
    exact (div_lt_iff₀ (sq_pos_of_pos ht)).mpr
      (hu.trans_lt (mul_lt_mul_of_pos_right (neg_lt.mpr hr) (sq_pos_of_pos ht)))

theorem log_tail_ge (hx : MDP μ h X V) (hh : Scale h) (hp : 0 < x) :
    (∀ᶠ n in atTop, 0 < (μ n).real {ω | x * h n ≤ X n ω}) ∧
    Tendsto (fun n => log ((μ n).real {ω | x * h n ≤ X n ω}) / h n^2) atTop
      (𝓝 (-(x^2/(2*V)))) :=
  hx.log_tail hh hp _ (fun n ω hω => (show x * h n < X n ω from hω).le)
    (fun n ω hω => le_trans hω (le_abs_self (X n ω)))

theorem log_tail_gt (hx : MDP μ h X V) (hh : Scale h) (hp : 0 < x) :
    (∀ᶠ n in atTop, 0 < (μ n).real {ω | x * h n < X n ω}) ∧
    Tendsto (fun n => log ((μ n).real {ω | x * h n < X n ω}) / h n^2) atTop
      (𝓝 (-(x^2/(2*V)))) :=
  hx.log_tail hh hp _ (fun _ => Subset.rfl)
    (fun n ω hω => le_trans (le_of_lt hω) (le_abs_self (X n ω)))

theorem log_tail_le (hx : MDP μ h X V) (hh : Scale h) (hp : 0 < x) :
    (∀ᶠ n in atTop, 0 < (μ n).real {ω | X n ω ≤ -x * h n}) ∧
    Tendsto (fun n => log ((μ n).real {ω | X n ω ≤ -x * h n}) / h n^2) atTop
      (𝓝 (-(x^2/(2*V)))) := by
  simpa only [neg_mul,le_neg] using hx.neg.log_tail_ge hh hp

theorem log_tail_lt (hx : MDP μ h X V) (hh : Scale h) (hp : 0 < x) :
    (∀ᶠ n in atTop, 0 < (μ n).real {ω | X n ω < -x * h n}) ∧
    Tendsto (fun n => log ((μ n).real {ω | X n ω < -x * h n}) / h n^2) atTop
      (𝓝 (-(x^2/(2*V)))) := by
  simpa only [neg_mul,lt_neg] using hx.neg.log_tail_gt hh hp

theorem log_tail_abs (hx : MDP μ h X V) (hh : Scale h) (hp : 0 < x) :
    (∀ᶠ n in atTop, 0 < (μ n).real {ω | x * h n ≤ |X n ω|}) ∧
    Tendsto (fun n => log ((μ n).real {ω | x * h n ≤ |X n ω|}) / h n^2) atTop
      (𝓝 (-(x^2/(2*V)))) :=
  hx.log_tail hh hp _ (fun n ω hω => le_trans (le_of_lt hω) (le_abs_self (X n ω)))
    (fun _ => Subset.rfl)

end ParticleReview.Moderate.MDP
