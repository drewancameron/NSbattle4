module

public import ParticleAdaptiveCutoff
public import ParticleAdaptiveDomination
import HistoricalHigherMoments

/-! # Terminal mass and logarithmic tails for adaptive rows (G5.47)

A small current maximum puts all live labels in the closed cut, including
any ties. Domination is applied to the expectation of the historical record.
Its constant may depend on the horizon but is independent of the row.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H : ℝ}

/-- G5.47 up to and including the ceiling event. The endpoint a = 0
will give positivity without any assumption of an atom-free live cloud. -/
theorem runLaw_real_currentMass_le (E : S.Envelope H) (n k : ℕ) (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | S.currentMass n ω k ≤ a} ≤
      exp (E.L * (2*H+1)) * a := by
  let s := M.mass ⁻¹' Iic a
  have hs : MeasurableSet s := M.measurable_mass measurableSet_Iic
  have hπ : M.prior.real s = a := by
    change M.prior.real (M.mass ⁻¹' Iic a) = _
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Iic, M.map_mass,
      ← measureReal_congr Iio_ae_eq_Iic, measureReal_def, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioo, min_eq_left ha.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]
  let f := s.indicator (1 : Point d → ℝ)
  have hf : Measurable f := measurable_one.indicator hs
  have hn : 0 ≤ f := indicator_nonneg fun _ _ => zero_le_one
  have hb (x) : |f x| ≤ 1 := by by_cases hx : x ∈ s <;> simp [f,hx]
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => S.recordMean_nonneg n ω k hn)
    (S.integrable_recordMean n k hf hb) 1
  rw [one_mul] at h
  have hmean := S.integral_recordMean_le_horizon E n k hH hk hf hn hb
  rw [integral_indicator_one hs, hπ] at hmean
  apply le_trans _ (h.trans hmean)
  refine measureReal_mono ?_
  intro ω hω
  change 1 ≤ S.recordMean n ω k f
  rw [S.recordMean_eq_liveMean_add_deleted]
  have hl : S.liveMean n ω k f = 1 := by
    have he (i : Label n) : f (S.live n ω k i) = 1 :=
      indicator_of_mem (show S.live n ω k i ∈ s from
        (S.mass_live_le_currentMass n ω k i).trans hω) _
    simp [liveMean,he,Label]
    positivity
  rw [hl]
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hn _)
    (by unfold population; positivity))

theorem ae_currentMass_pos (E : S.Envelope H) (n k : ℕ) (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, 0 < S.currentMass n ω k := by
  have h := S.runLaw_real_currentMass_le E n k hH hk (a := 0) (by simp)
  rw [mul_zero] at h
  rw [ae_iff]
  simpa [not_lt, ← measureReal_eq_zero_iff] using le_antisymm h measureReal_nonneg

/-- If envelopes are available on every fixed horizon, both logarithms
have positive inputs simultaneously at every finite event on the row. -/
theorem positiveCutoffs (hE : ∀ H : ℝ, 0 ≤ H → Nonempty (S.Envelope H)) :
    S.PositiveCutoffs := by
  intro n
  have hp : ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, 0 < S.currentMass n ω k := by
    refine ae_all_iff.mpr fun k => ?_
    obtain ⟨E⟩ := hE k (by positivity)
    apply S.ae_currentMass_pos E n k (by positivity)
    have hN : 1 ≤ population n := by unfold population; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) k) hN).trans
      (Nat.le_ceil _)
  filter_upwards [hp] with ω hω k
  refine ⟨hω k, ?_⟩
  cases k with
  | zero => simp [revealedMass]
  | succ k => exact (hω k).trans_eq (S.revealedMass_succ n ω k).symm

/-- G5.47 at the last completed event, with the actual row law. -/
theorem runLaw_real_currentClock_terminal_tail (E : S.Envelope H) (n : ℕ) (hH : 0 ≤ H)
    {y : ℝ} (hy : 0 ≤ y) :
    (runLaw M.toSamplerData n).real
      {ω | y < -log (S.currentMass n ω (completed n H))} ≤
      min 1 (exp (E.L * (2*H+1)) * exp (-y)) := by
  apply le_min measureReal_le_one
  apply le_trans _ (S.runLaw_real_currentMass_le E n (completed n H) hH (Nat.floor_le_ceil _)
    (a := exp (-y)) ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hy)⟩)
  refine measureReal_mono ?_
  intro ω hω
  let q := S.currentMass n ω (completed n H)
  change q ≤ exp (-y)
  rcases (S.currentMass_bounds n ω (completed n H)).1.eq_or_lt with h | h
  · exact h.ge.trans (exp_pos _).le
  · change y < -log q at hω
    exact ((log_lt_iff_lt_exp h).mp (show log q < -y by linarith)).le

/-- Shift by the logarithm of the deterministic mean-envelope constant
to obtain a unit exponential tail, uniformly in the row. -/
theorem currentClock_terminal_moment_order (E : S.Envelope H) (n p : ℕ)
    (hp : 0 < p) (hH : 0 ≤ H) :
    let Y := fun ω => -log (S.currentMass n ω (completed n H))
    MemLp Y p (runLaw M.toSamplerData n) ∧
      lpNorm Y p (runLaw M.toSamplerData n) ≤ E.L * (2*H+1) + p := by
  intro Y
  let A := E.L * (2*H+1)
  have ha : 0 ≤ A := mul_nonneg E.pos.le (by positivity)
  have hm : Measurable Y := (measurable_log.comp (S.measurable_currentMass n _)).neg
  have hn (ω) : 0 ≤ Y ω := by
    obtain ⟨h₀,h₁⟩ := S.currentMass_bounds n ω (completed n H)
    exact neg_nonneg.mpr (log_nonpos h₀ h₁)
  have ht (u : ℝ) (hu : 0 < u) :
      (runLaw M.toSamplerData n).real {ω | A + 1*u < Y ω} ≤ exp (-u) := by
    apply (S.runLaw_real_currentClock_terminal_tail E n hH
      (y := A + 1*u) (by positivity)).trans
    apply (min_le_right _ _).trans
    rw [← exp_add]
    exact le_of_eq (congrArg exp (show A + -(A + 1*u) = -u by ring))
  simpa only [one_mul] using lpNorm_le_add_mul_nat_of_exp_tail p hp hm hn ha zero_le_one ht

end ParticleReview.AdaptiveRule
