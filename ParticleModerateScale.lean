module

public import ParticleLateModerateShell

/-! # Speeds and negligible events for moderate deviations

The sequence is indexed by rows, with population (n+2). All probability
upper bounds allow outer events, even for suprema over uncountable classes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Moderate

structure Scale (h : ℕ → ℝ) : Prop where
  grow : Tendsto h atTop atTop
  small : Tendsto (fun n => h n / Real.sqrt (population n)) atTop (𝓝 0)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {h : ℕ → ℝ}
  {μ : ∀ n, Measure (Ω n)} {E F : ∀ n, Set (Ω n)} {X Y Z : ∀ n, Ω n → ℝ}

def Negligible (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ) (E : ∀ n, Set (Ω n)) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, (μ n).real (E n) ≤ Real.exp (-L * h n ^ 2)

def Small (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Negligible μ h (fun n => {ω | ε * h n ≤ |X n ω|})

def Equivalent (μ : ∀ n, Measure (Ω n)) (h : ℕ → ℝ) (X Y : ∀ n, Ω n → ℝ) : Prop :=
  Small μ h (fun n ω => X n ω - Y n ω)

theorem Scale.pos (hh : Scale h) : ∀ᶠ n in atTop, 0 < h n :=
  hh.grow.eventually (eventually_gt_atTop 0)

theorem Scale.speed (hh : Scale h) : Tendsto (fun n => h n ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hh.grow

theorem Scale.absorb (hh : Scale h) {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ n in atTop, C * Real.exp (a * h n ^ 2) ≤ Real.exp (b * h n ^ 2) := by
  filter_upwards [(hh.speed.const_mul_atTop (sub_pos.mpr hab)).eventually
    (eventually_ge_atTop C)] with n hn
  rw [show b * h n ^ 2 = (b-a) * h n ^ 2 + a * h n ^ 2 by ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp ((b-a)*h n ^ 2)]

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem Negligible.mono (hE : Negligible μ h E) (he : ∀ᶠ n in atTop, F n ⊆ E n) :
    Negligible μ h F := by
  intro L hL
  filter_upwards [hE L hL, he] with n hn hs
  exact (measureReal_mono hs).trans hn

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Negligible.union (hE : Negligible μ h E) (hh : Scale h) (hF : Negligible μ h F) :
    Negligible μ h (fun n => E n ∪ F n) := by
  intro L hL
  filter_upwards [hE (L+1) (by linarith), hF (L+1) (by linarith),
    hh.absorb (by linarith : -(L+1) < -L) 2] with n hn hm ha
  rw [two_mul] at ha
  exact (measureReal_union_le ..).trans ((add_le_add hn hm).trans ha)

theorem Small.add (hX : Small μ h X) (hh : Scale h) (hY : Small μ h Y) :
    Small μ h (fun n ω => X n ω + Y n ω) := by
  intro ε hε
  refine ((hX _ (half_pos hε)).union hh (hY _ (half_pos hε))).mono ?_
  filter_upwards with n ω he
  simp only [mem_ofPred_eq, mem_union] at *
  by_contra! H
  linarith [abs_add_le (X n ω) (Y n ω)]

theorem Equivalent.trans (hxy : Equivalent μ h X Y) (hh : Scale h) (hyz : Equivalent μ h Y Z) :
    Equivalent μ h X Z := by
  simpa [Equivalent] using Small.add hxy hh hyz

end ParticleReview.Moderate
