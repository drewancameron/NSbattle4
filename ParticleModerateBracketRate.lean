module

public import ParticleModerateBracketRateTilt

/-! # Quadratic log moment generating functions give scalar moderate deviations

Two opposite tilts give the upper tail. For the lower bound compare the
tilted mass near the requested point with two displaced tilts. The
displacement is chosen to give a strict exponential gap on the complement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real
namespace ParticleReview.Moderate

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {h : ℕ → ℝ} {X : ∀ n, Ω n → ℝ} {V : ℝ}

theorem QuadraticMGF.upper (hm : QuadraticMGF μ h X V) (hh : Scale h) (hv : 0 < V)
    (x : ℝ) (hx : 0 < x) (r : ℝ) (hr : r < x^2/(2*V)) :
    ∀ᶠ n in atTop, (μ n).real {ω | x * h n ≤ |X n ω|} ≤ exp (-r*h n^2) := by
  let θ := x/V
  let I := x^2/(2*V)
  let ε := (I-r)/2
  have ht : 0 < θ := by unfold θ; positivity
  have hε : 0 < ε := half_pos (sub_pos.mpr hr)
  have hid : θ^2*V/2 = I := by unfold θ I; field_simp
  have htx : θ*x = 2*I := by unfold θ I; field_simp
  have hgap : θ^2*V/2+ε < θ*x-r := by
    unfold ε at hε ⊢
    linarith only [hid,htx,hε]
  filter_upwards [hh.pos,hm θ ε hε,hm (-θ) ε hε,hh.absorb hgap 2] with n hn ha hb hg
  have ht' := tilt_tail hn ht x ha.1 hb.1
  apply (mul_le_mul_iff_right₀ (exp_pos (θ*x*h n^2))).mp
  apply ht'.trans
  have hb' := hb.2.2
  rw [neg_sq] at hb'
  apply (add_le_add ha.2.2 hb').trans
  rw [← two_mul,← exp_add,← add_mul,← sub_eq_add_neg]
  exact hg

private theorem displaced {θ s x δ V I ε : ℝ} (hθ : θ*V = x)
    (hs : s*V = δ) (hI : θ^2*V/2 = I) (hg : 3*ε ≤ s*δ/2) :
    -s*(x+δ) + ((θ+s)^2*V/2+ε) ≤ I-2*ε ∧
    s*(x-δ) + ((θ-s)^2*V/2+ε) ≤ I-2*ε := by
  constructor <;> linarith only [hI,hg,congrArg (s*·) hθ,congrArg (s*·) hs]

private theorem tilted_upper {a b c u : ℝ} (h : ℝ) (hab : a+b ≤ c)
    (hu : u ≤ exp (b*h^2)) : exp (a*h^2)*u ≤ exp (c*h^2) := by
  apply (mul_le_mul_of_nonneg_left hu (exp_nonneg _)).trans
  rw [← exp_add,← add_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (sq_nonneg _))

theorem QuadraticMGF.lower (hm : QuadraticMGF μ h X V) (hh : Scale h) (hv : 0 < V)
    (hx : ∀ n, Measurable (X n)) (x δ : ℝ) (hδ : 0 < δ) (r : ℝ) (hr : x^2/(2*V) < r) :
    ∀ᶠ n in atTop, exp (-r*h n^2) ≤ (μ n).real {ω | |X n ω - x * h n| < δ * h n} := by
  let θ := x/V
  let I := x^2/(2*V)
  let a := min δ ((r-I)/(2*(|θ|+1)))
  have hgap : 0 < r-I := sub_pos.mpr hr
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ δ := min_le_left ..
  have hb : a*(2*(|θ|+1)) ≤ r-I :=
    (le_div_iff₀ (by positivity : 0 < 2*(|θ|+1))).mp (min_le_right ..)
  let s := a/V
  have hs : 0 < s := by unfold s; positivity
  let ε := min ((r-I)/4) (s*a/6)
  have hε : 0 < ε := by unfold ε; positivity
  have ht : θ*V = x := div_mul_cancel₀ _ hv.ne'
  have hid : θ^2*V/2 = I := by unfold θ I; field_simp
  have htx : θ*x = 2*I := by unfold θ I; field_simp
  have hx' : θ*x+|θ| * a+(-r) ≤ I-2*ε := by
    linarith only [hb,ha,htx,show ε ≤ (r-I)/4 from min_le_left ..]
  obtain ⟨hp,hq⟩ := displaced ht (show s*V = a from div_mul_cancel₀ _ hv.ne') hid
    (show 3*ε ≤ s*a/2 by linarith only [show ε ≤ s*a/6 from min_le_right ..])
  have hsep : I-2*ε < θ^2*V/2-ε := by linarith
  filter_upwards [hh.pos,hm θ ε hε,hm (θ+s) ε hε,hm (θ-s) ε hε,hh.absorb hsep 4]
    with n hn h₀ h₁ h₂ hab
  by_contra! hbad
  have hsub : {ω | |X n ω-x*h n| < a*h n} ⊆ {ω | |X n ω-x*h n| < δ*h n} := by
    intro ω hω
    exact lt_of_lt_of_le hω (mul_le_mul_of_nonneg_right ha' hn.le)
  have hprob := (measureReal_mono (μ := μ n) hsub).trans hbad.le
  have hgood := tilted_upper (h n) hx' hprob
  rw [mul_comm] at hgood
  have hplus := tilted_upper (h n) hp h₁.2.2
  have hminus := tilted_upper (h n) hq h₂.2.2
  have hi := tilt_interval hn hs x a (hx n) h₀.1 h₁.1 h₂.1
  have he := (hab.trans h₀.2.1).trans (hi.trans (add_le_add hgood (add_le_add hplus hminus)))
  linarith only [he,exp_pos ((I-2*ε)*h n^2)]

/-- For any positive limiting variance the upper and local lower bounds
hold at every fixed threshold, including neighborhoods of zero. -/
theorem QuadraticMGF.mdp (hm : QuadraticMGF μ h X V) (hh : Scale h) (hv : 0 < V)
    (hx : ∀ n, Measurable (X n)) : MDP μ h X V :=
  ⟨hv,hm.upper hh hv,hm.lower hh hv hx⟩

end ParticleReview.Moderate
