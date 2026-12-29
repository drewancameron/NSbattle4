module

public import ParticleModerateFitGap
import all ParticleLatePosteriorEnvelope

/-! # An all-event bound in every fixed integer moment

The event and the bounded test may depend on the entire stream.
Only the dominated statistic needs to be measurable.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem gram_lp (B : ℝ) {p : ℕ} (hp : 0 < p) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ U : Noise M.toSamplerData n → ℝ, Measurable U →
      (∀ ω, ∃ (f : Point d → ℝ) (k : ℕ), (∀ x, |f x| ≤ B) ∧
        |U ω| ≤ lateCov S f f n ω k k) →
      MemLp U p (runLaw M.toSamplerData n) ∧ lpNorm U p (runLaw M.toSamplerData n) ≤ K := by
  let A := 2*(4*B)^2
  let K := A + 2*(90*gapCost p B)
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 0 ≤ K := by unfold K gapCost; positivity
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop 15] with n hn
  intro U hm hb
  let μ := runLaw M.toSamplerData n
  choose Y hy hi hc hd using fun b => scoreGap_finite_lp S hp hn 0 b B
  let Z (b : ℕ) := (fun _ : Noise M.toSamplerData n => A) + (fun ω => 2 * Y b ω)
  have hz (b ω) : 0 ≤ Z b ω := add_nonneg hA (mul_nonneg zero_le_two (hy b ω))
  have hu (b) : MemLp (Z b) p μ := (memLp_const _).add ((hi b).const_mul _)
  have hk (b) : lpNorm (Z b) p μ ≤ K := by
    have hr : lpNorm (Y b) p μ ≤ 90*gapCost p B := by simpa using hc b
    unfold Z
    refine (lpNorm_add_le (memLp_const A) (by exact_mod_cast hp)).trans ?_
    rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,one_rpow,mul_one,
      Real.norm_eq_abs,abs_of_nonneg hA,fit_const_mul zero_le_two]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr zero_le_two)
  have hdom (ω) : ∀ᶠ b in atTop, |U ω|^p ≤ |Z b ω|^p := by
    obtain ⟨f,k,bf,hf⟩ := hb ω
    filter_upwards [eventually_ge_atTop k] with b hkb
    have hu' : k ≤ completed n ((0:ℕ)+(b:ℝ)) := by
      apply hkb.trans
      apply Nat.le_floor
      unfold population
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) n]
    have h0 : completed n (0:ℕ) = 0 := by simp [completed]
    have hs := hd b ω bf _ k le_rfl (by omega) hu'
    rw [scoreGap_comm] at hs
    have hfam : familyEnvelope S 0 2 n ω = 1 := by
      simp [familyEnvelope,completed,familyRecordCount,Label,population,
        show (n:ℝ)+2 ≠ 0 by positivity]
    have hbase := initial_gram_bound S (ω := ω) (l := 0) bf le_rfl
    rw [Nat.cast_zero,hfam] at hbase
    have ht := (le_abs_self _).trans (lateCov_sub_bound S f n ω k (completed n (0:ℕ)) one_pos)
    rw [Nat.cast_zero] at hs ht
    rw [abs_of_nonneg (hz b ω)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ p
    change |U ω| ≤ 2*(4*B)^2 + 2*Y b ω
    linarith only [ht,hbase,hf,hs]
  have hi' (b) : Integrable (fun ω => |Z b ω|^p) μ := (hu b).integrable_norm_pow hp.ne'
  have he (b) : (∫ ω, |Z b ω|^p ∂μ) ≤ K^p := by
    rw [← fit_power hp (hu b)]
    exact pow_le_pow_left₀ lpNorm_nonneg (hk b) _
  have hs := integral_eventual_bound (μ := μ) (pow_nonneg hK p)
    ((continuous_abs.measurable.comp hm).pow_const p)
    (fun ω => pow_nonneg (abs_nonneg (U ω)) p) (fun b ω => pow_nonneg (abs_nonneg (Z b ω)) p) hi' he hdom
  have hu' := fit_mem hp hm.aestronglyMeasurable hs.1
  refine ⟨hu',le_of_pow_le_pow_left₀ hp.ne' hK ?_⟩
  rw [fit_power hp hu']
  exact hs.2

end ParticleReview.Shrinking
