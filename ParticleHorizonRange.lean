module

public import ParticleHorizonLive
public import ParticleHorizonRangeRecord
public import ParticleFamilyLive

/-! # Uniform live laws on growing intervals

The time supremum is taken before the row norm. The tests may change
deterministically with population, with one common envelope. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {B : ℝ}

private theorem live_bdd {f : Point d → ℝ} (bf : ∀ x, |f x| ≤ B) (n : ℕ)
    (ω : Noise M.toSamplerData n) (H : ℝ) :
    BddAbove (range fun t : ClockInterval H =>
      |S.liveMean n ω (completed n t) f - fluidLiveMean M t f|) :=
  ⟨B+B, forall_mem_range.mpr fun t => (abs_sub _ _).trans
    (add_le_add (abs_liveMean S bf n ω _) (abs_fluidLiveMean M t.2.1 bf))⟩

/-- A bound on the unscaled physical live error. The constant is uniform
over all choices of the deterministic test in the envelope. -/
theorem live_horizon_lp_bound (hrev : S.Reversible) (B : ℝ) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H → ∀ (n : ℕ) {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ B) →
      let Y := supError H (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f)
      MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤
        A * (exp (recordExponent M * H) / sqrt (population n)) := by
  obtain ⟨K,hK,hh⟩ := horizon_live S hrev p hp
  refine ⟨K * max 1 B,by positivity,?_⟩
  intro H hH n f hf bf Y
  have hy := unscale_horizon (M := M) (n := n) (H := H) (p := p)
    (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f) (hh hH n hf bf)
  exact ⟨hy.1, hy.2.trans_eq (by ring)⟩

variable {f : ℕ → Point d → ℝ} {H : ℕ → ℝ}

/-- Vanishing time-supremum errors in every fixed positive integer Lp.
The horizon may grow as long as its exponential cost is o(√N). -/
theorem live_horizon_lp (hrev : S.Reversible) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, |f n x| ≤ B) (p : ℕ) (hp : 0 < p) (hH : ∀ n, 0 ≤ H n)
    (hr : Tendsto (fun n => exp (recordExponent M * H n) / sqrt (population n)) atTop (𝓝 0)) :
    let Y n := supError (H n) (fun ω t =>
      S.liveMean n ω (completed n t) (f n) - fluidLiveMean M t (f n))
    (∀ n, MemLp (Y n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Y n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := live_horizon_lp_bound S hrev B p hp
  have hl n := ha (hH n) n (hf n) (bf n)
  exact ⟨fun n => (hl n).1, squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hl n).2)
    (by simpa using hr.const_mul A)⟩

/-- In particular the full interval up to c log N is allowed, including
its right endpoint and the original post-replacement live observations. -/
theorem live_log_lp (hrev : S.Reversible) (hf : ∀ n, Measurable (f n))
    (bf : ∀ n x, |f n x| ≤ B) (p : ℕ) (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (hsmall : c < 1 / (2 * recordExponent M)) :
    let Y n := supError (c * log (population n)) (fun ω t =>
      S.liveMean n ω (completed n t) (f n) - fluidLiveMean M t (f n))
    (∀ n, MemLp (Y n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Y n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  apply live_horizon_lp S hrev hf bf p hp
  · intro n
    exact mul_nonneg hc (log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]))
  · exact exp_horizon_log (recordExponent_pos M) hsmall (Eventually.of_forall fun _ => le_rfl)

/-- Time-uniform Markov bound, with the probability taken on the original row. -/
theorem live_horizon_bound (hrev : S.Reversible) (B : ℝ) {ε : ℝ}
    (hε : 0 < ε) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {H : ℝ}, 0 ≤ H → ∀ (n : ℕ) {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ B) →
      (runLaw M.toSamplerData n).real {ω | ∃ t ∈ Icc 0 H,
        ε ≤ |S.liveMean n ω (completed n t) f - fluidLiveMean M t f|} ≤
      A * (exp (recordExponent M * H) / sqrt (population n))^p := by
  obtain ⟨A,hA,ha⟩ := live_horizon_lp_bound S hrev B p hp
  refine ⟨A^p / ε^p,by positivity,?_⟩
  intro H hH n f hf bf
  let X := supError H (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f)
  let μ := runLaw M.toSamplerData n
  obtain ⟨hm,hl⟩ := ha hH n hf bf
  have hx : MemLp X p μ := hm
  have hpow := pow_le_pow_left₀ lpNorm_nonneg hl p
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx.aestronglyMeasurable,
    ENNReal.toReal_natCast] at hpow
  simp only [Real.rpow_natCast] at hpow
  rw [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _)
    hp.ne',mul_pow A] at hpow
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hε _),mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (X ω)) p)
      (hx.integrable_norm_pow hp.ne') (ε^p)).trans hpow)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε.le _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨t,ht,he⟩
  have h : ε ≤ X ω := he.trans (le_ciSup (live_bdd S bf n ω H) ⟨t,ht⟩)
  exact pow_le_pow_left₀ hε.le (h.trans (le_abs_self _)) p

end ParticleReview.Shrinking
