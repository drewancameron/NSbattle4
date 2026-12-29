module

public import ParticleLatePosterior

/-! # Integrable envelopes for completed G3 fits

The diagonal can use any bounded mark selected from the row at any
finite event. On each finite extension of an initial horizon one
common random variable controls the score tail. Fatou's lemma allows
the upper endpoint of that extension to tend to infinity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Domination need only hold eventually at each sample. -/
private theorem integral_eventual_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable X) (hx : ∀ ω, 0 ≤ X ω) (hy : ∀ b ω, 0 ≤ Y b ω)
    (hi : ∀ b, Integrable (Y b) μ) (hc : ∀ b, (∫ ω, Y b ω ∂μ) ≤ C)
    (hd : ∀ ω, ∀ᶠ b in atTop, X ω ≤ Y b ω) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) ≤ C := by
  have hu (b) : (∫⁻ ω, ENNReal.ofReal (Y b ω) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi b) (ae_of_all _ (hy b))]
    exact ENNReal.ofReal_le_ofReal (hc b)
  have hh : (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ ω, liminf (fun b => ENNReal.ofReal (Y b ω)) atTop ∂μ := by
        refine lintegral_mono fun ω => le_liminf_of_le (by isBoundedDefault) ?_
        exact (hd ω).mono fun _ h => ENNReal.ofReal_le_ofReal h
      _ ≤ _ := (lintegral_liminf_le' (f := fun b ω => ENNReal.ofReal (Y b ω))
        (fun b => (hi b).aemeasurable.ennreal_ofReal)).trans
          (liminf_le_of_frequently_le' (.of_forall hu))
  have hn : 0 ≤ᵐ[μ] X := ae_of_all _ hx
  have hX : Integrable X μ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hX hn] at hh
  exact ⟨hX,(ENNReal.ofReal_le_ofReal_iff hC).mp hh⟩

private theorem initial_gram_bound {n l : ℕ} {ω : Noise M.toSamplerData n}
    {f : Point d → ℝ} {B : ℝ} (bf : ∀ x, |f x| ≤ B) {j : ℕ} (hj : j ≤ completed n l) :
    lateCov S f f n ω j j ≤ (4*B)^2 * familyEnvelope S l 2 n ω := by
  have hB := (abs_nonneg _).trans (bf 0)
  rw [lateCov,familyEnvelope,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← sq,← sq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((totalScore_bound S bf n j a ω).trans
    (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hj) (by positivity))) _

/-- Excess over a fixed-time family envelope has uniformly small mean.
The selected mark, event, and even the sign of the statistic may depend
on the stream. Only the statistic itself has to be measurable. -/
theorem gram_excess_mean {n : ℕ} (hn : 15 ≤ n) (l : ℕ) {B : ℝ}
    {U : Noise M.toSamplerData n → ℝ} (hm : Measurable U)
    (hb : ∀ ω, ∃ (f : Point d → ℝ) (k : ℕ), (∀ x, |f x| ≤ B) ∧
      |U ω| ≤ lateCov S f f n ω k k) :
    let X := fun ω => max (|U ω| - 2*(4*B)^2*familyEnvelope S l 2 n ω) 0
    Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤ 2*(20160*exp (7/4)*B^2*exp (-(l:ℝ)/4)) := by
  intro X
  have hE : Measurable (familyEnvelope S l 2 n) := by
    exact (Finset.measurable_fun_sum _ fun a _ =>
      (((measurable_familyRecordCount S n (completed n l) a).mono
        ((completedFiltration M.toSamplerData n).le _) le_rfl).pow_const 2)).div_const _
  have hx : Measurable X := (((continuous_abs.measurable.comp hm).sub (hE.const_mul _)).max measurable_const)
  choose Y hy hi hc hd using fun b => scoreGap_finite S hn l b B
  refine integral_eventual_bound (Y := fun b ω => 2 * Y b ω) (by positivity) hx
    (fun _ => le_max_right ..) (fun b ω => mul_nonneg zero_le_two (hy b ω))
    (fun b => (hi b).const_mul _) (fun b => ?_) ?_
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hc b) zero_le_two
  intro ω
  obtain ⟨f,k,bf,hk⟩ := hb ω
  filter_upwards [eventually_ge_atTop k] with b hkb
  refine max_le (sub_le_iff_le_add.mpr (hk.trans ?_)) (mul_nonneg zero_le_two (hy b ω))
  by_cases h : k ≤ completed n l
  · have he := initial_gram_bound S (ω := ω) (l := l) bf h
    have h0 := familyEnvelope_nonneg S l 2 n ω
    linarith only [he,hy b ω,mul_nonneg (sq_nonneg (4*B)) h0]
  · have hl : completed n l ≤ k := (lt_of_not_ge h).le
    have hu : k ≤ completed n ((l:ℝ)+b) := by
      apply hkb.trans
      apply Nat.le_floor
      unfold population
      nlinarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) b,
        Nat.cast_nonneg (α := ℝ) n]
    have hs := hd b ω bf _ _ le_rfl hl hu
    rw [scoreGap_comm] at hs
    have hc' := (le_abs_self _).trans (lateCov_sub_bound S f n ω k (completed n l) one_pos)
    linarith only [hc',hs,initial_gram_bound S (ω := ω) (l := l) bf le_rfl]

end ParticleReview.Shrinking
