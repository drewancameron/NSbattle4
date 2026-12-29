module

public import ParticleAdaptiveLogTail
import ParticleAdaptiveRevealedGap
import ClockTaylorBound
import ParticleHitCenter

/-! # Uniform Taylor remainder for the adaptive physical clocks (G5.48–51)

The terminal current mass bounds both cutoffs from below. Where a cutoff
is small, its deviation from the fluid mass absorbs the squared localization
threshold. The resulting cubic envelope uses the terminal logarithm and
the scaled current mass supremum at order 3p on the same run.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H : ℝ}

/-- Monotonicity on completed events holds pathwise, including knots and H. -/
theorem terminal_currentMass_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t q : ℝ} (ht : t ∈ Icc 0 H)
    (hq : q = S.currentMass n ω (completed n t) ∨ q = S.revealedMass n ω (completed n t)) :
    S.currentMass n ω (completed n H) ≤ q := by
  have h := S.antitone_currentMass n ω (show completed n t ≤ completed n H from
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity)))
  rcases hq with rfl | rfl
  · exact h
  exact h.trans (sub_nonneg.mp (S.revealed_sub_current_le_initialSpacing n ω _).1)

/-- For the revealed mass shift the comparison time back by one mesh.
On the initial cell the revealed mass is exactly one. -/
theorem scaled_physicalMass_sub_r_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t q : ℝ} (ht : t ∈ Icc 0 H)
    (hq : q = S.currentMass n ω (completed n t) ∨ q = S.revealedMass n ω (completed n t)) :
    sqrt (population n) * |q - r t| ≤ S.scaledCurrentCutoffSup n H ω + 1 := by
  have hc := S.le_scaledCurrentCutoffSup n ω ht
  rcases hq with rfl | rfl
  · exact hc.trans (le_add_of_nonneg_right zero_le_one)
  have hN : 1 ≤ population n := by unfold population; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hp := zero_lt_one.trans_le hN
  have hs : sqrt (population n) * (1 / population n) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hp, one_mul]
    exact sqrt_le_self_iff.mpr (Or.inr hN)
  rw [S.revealedMass_completed_shift]
  split_ifs with he
  · have hr : |r 0 - r t| ≤ 1 / population n :=
      (r_lipschitz le_rfl ht.1).trans (by simpa [abs_of_nonneg ht.1] using he.le)
    have h0 := (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)).trans hc
    rw [show r 0 = 1 by simp [r]] at hr
    exact ((mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)).trans hs).trans
      (le_add_of_nonneg_left h0)
  let s := t - 1 / population n
  have hs0 : 0 ≤ s := sub_nonneg.mpr (le_of_not_gt he)
  have hst : s ≤ t := sub_le_self _ (by positivity)
  have hr : |r s - r t| ≤ 1 / population n := by
    apply (r_lipschitz hs0 ht.1).trans
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
    exact (sub_sub_cancel t _).le
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (r s) _) (sqrt_nonneg _)).trans
  rw [mul_add]
  exact add_le_add (S.le_scaledCurrentCutoffSup n ω (show s ∈ Icc 0 H from
    ⟨hs0,hst.trans ht.2⟩)) ((mul_le_mul_of_nonneg_left hr (sqrt_nonneg _)).trans hs)

/-- One envelope for both clocks, independent of the moment order. -/
def clockTaylorBound (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  (1 / ((r H/2)^2 * sqrt (population n))) *
    (1 + (-log (S.currentMass n ω (completed n H))) + (S.scaledCurrentCutoffSup n H ω + 1))^3

theorem measurable_clockTaylorBound (n : ℕ) (hH : 0 ≤ H) :
    Measurable (S.clockTaylorBound n H) :=
  ((measurable_const.add (measurable_log.comp (S.measurable_currentMass n _)).neg).add
    ((S.measurable_scaledCurrentCutoffSup n hH).add_const _)).pow_const 3 |>.const_mul _

/-- The exceptional set is independent of time and of the cutoff convention. -/
theorem ae_clockTaylor_le (E : S.Envelope H) (hH : 0 ≤ H) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ t ∈ Icc 0 H, ∀ q : ℝ,
      (q = S.currentMass n ω (completed n t) ∨ q = S.revealedMass n ω (completed n t)) →
      |sqrt (population n) * (-log q - t) + sqrt (population n) * (q - r t) / r t| ≤
        S.clockTaylorBound n H ω := by
  filter_upwards [S.ae_currentMass_pos E n (completed n H) hH (Nat.floor_le_ceil _)]
    with ω hp t ht q hq
  have hl := S.terminal_currentMass_le n ω ht hq
  have hy := neg_nonneg.mpr (log_nonpos hp.le (S.currentMass_bounds n ω (completed n H)).2)
  have h := scaled_clock_taylor_le ht (by unfold population; positivity : 0 < population n)
    (hp.trans_le hl) hy (neg_le_neg (log_le_log hp hl)) (S.scaled_physicalMass_sub_r_le n ω ht hq)
  exact h.trans_eq (by rw [clockTaylorBound,one_div,div_eq_mul_inv,mul_comm])

private theorem cube_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} {B : ℝ} (hn : ∀ ω, 0 ≤ f ω)
    (hf : MemLp f (↑(3*p : ℕ)) μ) (hb : lpNorm f (↑(3*p : ℕ)) μ ≤ B) :
    MemLp (fun ω => f ω ^ 3) p μ ∧ lpNorm (fun ω => f ω ^ 3) p μ ≤ B ^ 3 := by
  have he : eLpNorm (fun ω => f ω ^ 3) p μ = eLpNorm f (↑(3*p : ℕ)) μ ^ 3 := by
    have h := eLpNorm_norm_rpow (p := p) f hf.aestronglyMeasurable
      (by norm_num : 0 < ((3 : ℕ) : ℝ))
    simpa only [Real.norm_of_nonneg (hn _), Real.rpow_natCast, ENNReal.ofReal_natCast,
      ENNReal.rpow_natCast, Nat.cast_mul, mul_comm (p : ENNReal)] using h
  refine ⟨?_, ?_⟩
  · unfold MemLp
    rw [he, pow_succ, pow_two]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hf hf) hf
  · rw [← toReal_eLpNorm, he, ENNReal.toReal_pow, toReal_eLpNorm]
    exact pow_le_pow_left₀ lpNorm_nonneg hb _

/-- G5.51. The common envelope has the required rate at every positive
integer order from the first row, without a deterministic lower cutoff. -/
theorem clockTaylorBound_moment {P : Type} (W : WalkFamily M P)
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (S.clockTaylorBound n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.clockTaylorBound n H) p (runLaw M.toSamplerData n) ≤ C / sqrt (population n) := by
  let q := 3*p
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : 1 ≤ (q : ENNReal) := by exact_mod_cast hq
  obtain ⟨B,hB,hb⟩ := S.scaledCurrentCutoff_moments_order W E hsel q hq hH
  let D := 1 + (E.L * (2*H+1) + q) + (B + 1)
  have hD : 0 ≤ D := by have := E.pos; unfold D; positivity
  refine ⟨D^3 / (r H/2)^2, div_nonneg (by positivity) (sq_nonneg _), fun n => ?_⟩
  obtain ⟨hm,hy⟩ := S.currentClock_terminal_moment_order E n q hq hH
  obtain ⟨hc,ht,_⟩ := hb n
  have h₁ : MemLp (fun _ => (1:ℝ)) q (runLaw M.toSamplerData n) := memLp_const _
  let F := (fun _ => (1 : ℝ)) + (fun ω => -log (S.currentMass n ω (completed n H))) +
    (S.scaledCurrentCutoffSup n H + fun _ => 1)
  have hn (ω) : 0 ≤ F ω := by
    obtain ⟨h₀,h₁⟩ := S.currentMass_bounds n ω (completed n H)
    have hy := neg_nonneg.mpr (log_nonpos h₀ h₁)
    have hc : 0 ≤ S.scaledCurrentCutoffSup n H ω :=
      Real.iSup_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (abs_nonneg _)
    dsimp [F]
    positivity
  have hF : lpNorm F q (runLaw M.toSamplerData n) ≤ D := by
    apply (lpNorm_add_le (h₁.add hm) hq').trans
    apply add_le_add
    · apply (lpNorm_add_le h₁ hq').trans
      exact add_le_add (by simp [hq.ne']) hy
    · apply (lpNorm_add_le hc hq').trans
      exact add_le_add ht (by simp [hq.ne'])
  obtain ⟨h₃,hh⟩ := cube_moment hn ((h₁.add hm).add (hc.add h₁)) hF
  let c := 1 / ((r H/2)^2 * sqrt (population n))
  have hcn : 0 ≤ c := div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))
  refine ⟨h₃.const_smul c, ?_⟩
  change lpNorm (c • (fun ω => F ω ^ 3)) p (runLaw M.toSamplerData n) ≤ _
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hcn]
  exact (mul_le_mul_of_nonneg_left hh hcn).trans_eq (by unfold c; ring)

end ParticleReview.AdaptiveRule
