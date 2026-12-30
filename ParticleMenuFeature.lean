module

public import ParticleAdaptiveSurvivor
public import BorelBirthBracket

/-! # Physical survivor features under walk selection

At event k+1 the fit sees the cloud after k replacements with the current
victim removed. All N−1 remaining labels count, including ties with the
deleted level. For a bounded Borel feature the survivor mean and the survivor
variance at the completed index of a fixed time converge in probability to
the fluid live mean and the fluid live variance. The only inputs are the
selected walk family and its envelope. No Gaussian form or schedule enters.
The fluid centres use the strict cut at the limiting time, where the mass
level is null, so the grid time may replace the limiting time. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview.Menu
variable {d : ℕ} {M : Model d} {P : Type}

/-- The mean of a feature over the N−1 survivors of the current deletion. -/
def survivor (M : Model d) (f : Point d → ℝ) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) : ℝ :=
  (∑ j : Fin (n+1), f (X ((victim M.toSamplerData X o).succAbove j))) / (n+1:ℝ)

/-- On the physical row this is the survivor mean used by the fit at birth k+1. -/
theorem survivor_live (S : AdaptiveRule M) (n k : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    survivor M f (S.live n ω k) (ω.2 k).1 = S.survivorMean n k ω f := rfl

theorem abs_survivor_le (M : Model d) {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {n : ℕ} (X : Label n → Point d) (o : OrderCode n) : |survivor M f X o| ≤ B := by
  unfold survivor
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < n+1), div_le_iff₀ (by positivity), mul_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun j : Fin (n+1) => fun _ => hb (X ((victim M.toSamplerData X o).succAbove j)))

/-- Survivor variance with divisor N−1, as second moment minus squared mean. -/
def spread (M : Model d) (f : Point d → ℝ) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) : ℝ :=
  survivor M (fun x => f x ^ 2) X o - survivor M f X o ^ 2

/-- Variance of the feature under the prior restricted to the strict cut at time s. -/
def fluidSpread (M : Model d) (f : Point d → ℝ) (s : ℝ) : ℝ :=
  fluidLiveMean M s (fun x => f x ^ 2) - fluidLiveMean M s f ^ 2

theorem spread_nonneg (M : Model d) (f : Point d → ℝ) {n : ℕ} (X : Label n → Point d)
    (o : OrderCode n) : 0 ≤ spread M f X o := by
  let g := fun j : Fin (n+1) => f (X ((victim M.toSamplerData X o).succAbove j))
  have h : (∑ j, g j) ^ 2 ≤ (n+1:ℝ) * ∑ j, g j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n+1))) g (fun _ => 1)
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    push_cast at h
    linarith only [h]
  have hN : (0:ℝ) < n+1 := by positivity
  change 0 ≤ (∑ j, g j ^ 2) / (n+1:ℝ) - ((∑ j, g j) / (n+1:ℝ)) ^ 2
  rw [sub_nonneg, div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [mul_le_mul_of_nonneg_right h hN.le]

/-- The completed grid time is within one event of the limiting time. -/
theorem grid_tendsto {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => (completed n s : ℝ) / population n) atTop (𝓝 s) := by
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n => s - 1 / population n) atTop (𝓝 s) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := s)).sub (Tendsto.const_div_atTop hn 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds ?_ ?_
  · intro n
    have hN : 0 < population n := by unfold population; positivity
    change s - 1 / population n ≤ (completed n s : ℝ) / population n
    rw [le_div_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
    have h := Nat.lt_floor_add_one (population n * s)
    unfold completed
    linarith only [h]
  · intro n
    have hN : 0 < population n := by unfold population; positivity
    change (completed n s : ℝ) / population n ≤ s
    rw [div_le_iff₀ hN, mul_comm]
    exact Nat.floor_le (mul_nonneg hN.le hs)

/-- Survivor means on the closed horizon, including time zero and the horizon. -/
theorem survivor_lln_closed (S : AdaptiveRule M) (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) {s : ℝ} (hs : s ∈ Set.Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |survivor M f (S.live n ω (completed n s)) (ω.2 (completed n s)).1 -
        fluidLiveMean M s f|}) atTop (𝓝 0) := by
  have hH : 0 ≤ H := hs.1.trans hs.2
  have hi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ hb)
  have hu := S.survivorMean_uniform W E hsel hH hf hi (half_pos hε)
  have hc := ((continuous_fluidLiveMean_borel M hf hb).tendsto s).comp (grid_tendsto hs.1)
  have hev := Metric.tendsto_nhds.mp hc (ε/2) (half_pos hε)
  refine (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) ENNReal.zero_ne_top).mp ?_
  rw [ENNReal.toReal_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hev] with n hn
  have hN : 0 < population n := by unfold population; positivity
  refine measureReal_mono ?_
  intro ω hω
  refine ⟨completed n s, Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le), ?_⟩
  have hω' : ε ≤ |S.survivorMean n (completed n s) ω f - fluidLiveMean M s f| := hω
  have hn' : |fluidLiveMean M ((completed n s : ℝ) / population n) f - fluidLiveMean M s f| <
      ε/2 := by
    rw [← Real.dist_eq]
    exact hn
  have ht := abs_sub_le (S.survivorMean n (completed n s) ω f)
    (fluidLiveMean M ((completed n s : ℝ) / population n) f) (fluidLiveMean M s f)
  change ε/2 < |S.survivorMean n (completed n s) ω f -
    fluidLiveMean M ((completed n s : ℝ) / population n) f|
  linarith only [hω', hn', ht]

/-- The fitted survivor mean of a bounded Borel feature at a fixed interior
time converges in probability to the fluid live mean. -/
theorem survivor_lln (S : AdaptiveRule M) (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) {s : ℝ} (hs : s ∈ Set.Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |survivor M f (S.live n ω (completed n s)) (ω.2 (completed n s)).1 -
        fluidLiveMean M s f|}) atTop (𝓝 0) :=
  survivor_lln_closed S W E hsel (Ioo_subset_Icc_self hs) hf hb ε hε

/-- Survivor variances on the closed horizon. -/
theorem spread_lln_closed (S : AdaptiveRule M) (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) {s : ℝ} (hs : s ∈ Set.Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |spread M f (S.live n ω (completed n s)) (ω.2 (completed n s)).1 -
        fluidSpread M f s|}) atTop (𝓝 0) := by
  let m₀ := fluidLiveMean M s f
  let a₀ := fluidLiveMean M s (fun x => f x ^ 2)
  let c := |m₀|
  have hc : 0 ≤ c := abs_nonneg _
  have hq : 0 < 2*(2*c+1) := by positivity
  let δ := min 1 (ε/(2*(2*c+1)))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε hq)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ*(2*(2*c+1)) ≤ ε := (le_div_iff₀ hq).mp (min_le_right _ _)
  have hb₂ (x : Point d) : |f x ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have h₁ := survivor_lln_closed S W E hsel hs (hf.pow_const 2) hb₂ (ε/2) (half_pos hε)
  have h₂ := survivor_lln_closed S W E hsel hs hf hb δ hδ
  have h := h₁.add h₂
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  let k := completed n s
  let a := survivor M (fun x => f x ^ 2) (S.live n ω k) (ω.2 k).1
  let m := survivor M f (S.live n ω k) (ω.2 k).1
  have hω' : ε ≤ |(a - m ^ 2) - (a₀ - m₀ ^ 2)| := hω
  by_contra hcon
  rw [mem_union, not_or] at hcon
  have ha : |a - a₀| < ε/2 := not_le.mp hcon.1
  have hm : |m - m₀| < δ := not_le.mp hcon.2
  have hx : |m - m₀ + 2*m₀| ≤ 1 + 2*c := by
    refine (abs_add_le _ _).trans (add_le_add (hm.le.trans hδ₁) ?_)
    rw [abs_mul, abs_two]
  have hp : |(m - m₀) * (m - m₀ + 2*m₀)| ≤ δ * (1 + 2*c) := by
    rw [abs_mul]
    exact mul_le_mul hm.le hx (abs_nonneg _) hδ.le
  have he : (a - m ^ 2) - (a₀ - m₀ ^ 2) = (a - a₀) - (m - m₀) * (m - m₀ + 2*m₀) := by ring
  rw [he] at hω'
  have ht := abs_sub (a - a₀) ((m - m₀) * (m - m₀ + 2*m₀))
  linarith only [hω', ht, ha, hp, hδ₂]

/-- The fitted survivor variance of a bounded Borel feature at a fixed interior
time converges in probability to the variance under the fluid live law. -/
theorem spread_lln (S : AdaptiveRule M) (W : WalkFamily M P) {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) {s : ℝ} (hs : s ∈ Set.Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |spread M f (S.live n ω (completed n s)) (ω.2 (completed n s)).1 -
        fluidSpread M f s|}) atTop (𝓝 0) :=
  spread_lln_closed S W E hsel (Ioo_subset_Icc_self hs) hf hb ε hε

end ParticleReview.Menu
