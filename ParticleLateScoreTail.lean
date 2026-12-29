module

public import ParticleLateScoreGap

/-! # Uniform score differences on the entire late run

A single event controls every pair of late indices. The probability
bound is uniform in all sufficiently large populations, with no
restriction on the final horizon. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {f : Point d → ℝ} {B ε : ℝ}

/-- The probability cost of a gap of squared empirical norm at least ε. -/
def scoreTail (B ε : ℝ) (l : ℕ) : ℝ :=
  20160 * exp (7/4) * B^2 * exp (-(l:ℝ)/4) / ε

theorem scoreTail_tendsto (B ε : ℝ) : Tendsto (scoreTail B ε) atTop (𝓝 0) := by
  have hh := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 4))
  unfold scoreTail
  simpa only [Function.comp_def,neg_div',mul_zero,zero_div] using
    (hh.const_mul (20160 * exp (7/4) * B^2)).div_const ε

private theorem enough_blocks (n l k : ℕ) : k ≤ completed n ((l:ℝ)+k) := by
  apply Nat.le_floor
  unfold population
  nlinarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) k,
    Nat.cast_nonneg (α := ℝ) n]

/-- The outer probability also permits the test to be selected from
the row. No measurability or reversibility is needed here. -/
theorem scoreGap_tail_all (B : ℝ) (n : ℕ) (hn : 15 ≤ n) (l : ℕ) (hε : 0 < ε) :
    (runLaw M.toSamplerData n).real {ω | ∃ f : Point d → ℝ, (∀ x, |f x| ≤ B) ∧
      ∃ j k, completed n l ≤ j ∧ completed n l ≤ k ∧ ε ≤ scoreGap S f n ω j k} ≤
    scoreTail B ε l := by
  let μ := runLaw M.toSamplerData n
  let A (b : ℕ) := {ω | ∃ f : Point d → ℝ, (∀ x, |f x| ≤ B) ∧
    ∃ j k, completed n l ≤ j ∧ j ≤ k ∧ k ≤ completed n ((l:ℝ)+b) ∧
      ε ≤ scoreGap S f n ω j k}
  have hm : Monotone A := by
    rintro b c hbc ω ⟨g,bg,j,k,hj,hjk,hk,he⟩
    exact ⟨g,bg,j,k,hj,hjk,hk.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Nat.cast_le.mpr hbc)) (by unfold population; positivity))),he⟩
  have hA (b) : μ.real (A b) ≤ scoreTail B ε l := by
    obtain ⟨X,hx,hi,he,hg⟩ := scoreGap_finite S hn l b B
    rw [scoreTail,le_div_iff₀ hε,mul_comm]
    refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hx) hi ε).trans he)
    apply mul_le_mul_of_nonneg_left _ hε.le
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ω ⟨g,bg,j,k,hj,hjk,hk,hh⟩
    exact hh.trans (hg ω bg j k hj hjk hk)
  have hlim : Tendsto (fun b => μ.real (A b)) atTop (𝓝 (μ.real (⋃ b, A b))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hm)
  refine le_trans (measureReal_mono ?_) (le_of_tendsto' hlim hA)
  rintro ω ⟨g,bg,j,k,hj,hk,hh⟩
  rcases le_total j k with h | h
  · exact mem_iUnion.mpr ⟨k,g,bg,j,k,hj,h,enough_blocks n l k,hh⟩
  · rw [scoreGap_comm] at hh
    exact mem_iUnion.mpr ⟨j,g,bg,k,j,hk,h,enough_blocks n l j,hh⟩

theorem scoreGap_tail (bf : ∀ x, |f x| ≤ B) (n : ℕ) (hn : 15 ≤ n) (l : ℕ) (hε : 0 < ε) :
    (runLaw M.toSamplerData n).real {ω | ∃ j k, completed n l ≤ j ∧ completed n l ≤ k ∧
      ε ≤ scoreGap S f n ω j k} ≤ scoreTail B ε l := by
  refine le_trans (measureReal_mono ?_) (scoreGap_tail_all S B n hn l hε)
  exact fun _ h => ⟨f,bf,h⟩

/-- The two indices may depend on the stream and may diverge at different speeds. -/
theorem scoreGap_moving (bf : ∀ x, |f x| ≤ B)
    {J K : ∀ n, Noise M.toSamplerData n → ℕ}
    (hJ : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω)
    (hK : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ K n ω) (hε : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ε ≤ scoreGap S f n ω (J n ω) (K n ω)}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨l,hl⟩ := ((scoreTail_tendsto B ε).eventually_lt_const hη).exists
  filter_upwards [eventually_ge_atTop 15,hJ l,hK l] with n hn hj hk
  refine lt_of_le_of_lt (measureReal_mono ?_) ((scoreGap_tail S bf n hn l hε).trans_lt hl)
  exact fun ω hω => ⟨_,_,hj ω,hk ω,hω⟩

end ParticleReview.Shrinking
