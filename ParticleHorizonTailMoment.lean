module

public import ParticleHorizonTailGap
import all ParticleHorizonTailGap

/-! # Equivalence to the infinite sum when the remaining weight is O(N⁻¹ᐟ²)

Vanishing oscillation suffices at the boundary scale. First control
the excess beyond an arbitrarily small fixed error on the event of a
missed clearance, then send the error to zero. No independence between
the selected index and the row is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ}
  {B D : ℝ} {δ : ℕ → ℝ}

/-- A deterministic bound on the root-scaled remaining weight, for
all sufficiently large populations and all streams. The selected
index itself may be unbounded on each row. -/
theorem infiniteTotal_index_root_lp (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (ho : VanishingOscillation M f)
    {J : ∀ n, Noise M.toSamplerData n → ℕ} (hm : ∀ n, Measurable (J n))
    (hD : 0 < D)
    (hw : ∀ᶠ n in atTop, ∀ ω, Real.sqrt (population n) * remainingWeight n (J n ω) ≤ D)
    (p : ℕ) (hp : 0 < p) :
    let Z := fun n ω => Real.sqrt (population n) *
      (infiniteTotal S f n ω - gridTotal S f n ω (J n ω))
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro Z
  have hZ (n) : Measurable (Z n) := by
    have hg := (measurable_from_prod_countable_left
      (f := fun z : Noise M.toSamplerData n × ℕ => gridTotal S f n z.1 z.2)
      (measurable_gridTotal S hf n)).comp (measurable_id.prodMk (hm n))
    exact ((measurable_infiniteTotal S hf n).sub hg).const_mul _
  have hB := (abs_nonneg _).trans (bf 0)
  have hz (n ω) : ‖Z n ω‖ ≤ Real.sqrt (population n) * (B+B) := by
    unfold Z
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (abs_infiniteTotal S bf n ω) (abs_gridTotal S bf n ω _))) (Real.sqrt_nonneg _)
  refine ⟨fun n => MemLp.of_bound (hZ n).aestronglyMeasurable _ (ae_of_all _ (hz n)),
    tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun _ => he.trans_le lpNorm_nonneg,?_⟩⟩
  intro ε hε
  let Y (n) (ω : Noise M.toSamplerData n) := max 0 (‖Z n ω‖ - ε/2)
  have hmY n : Measurable (Y n) := measurable_const.max ((hZ n).norm.sub_const _)
  have hY n ω : ‖Y n ω‖ ≤ Real.sqrt (population n) * (B+B) := by
    rw [Real.norm_of_nonneg (show 0 ≤ Y n ω from le_max_left ..)]
    exact (max_le (norm_nonneg _) (sub_le_self _ (half_pos hε).le)).trans (hz n ω)
  obtain ⟨b,hb,hcut⟩ := infiniteTotal_tail_cut S bf ho (div_pos (half_pos hε) hD)
  let H := b+1
  have hH : 0 ≤ H := by unfold H; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have he : ∀ᶠ n in atTop, ∀ ω, S.currentMass n ω (completed n H) < r b → Y n ω = 0 := by
    filter_upwards [hw,((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop D).eventually_lt_const
        (show 0 < r H from Real.exp_pos _)] with n hn ht
    intro ω hω
    have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
    have hj : completed n H ≤ J n ω := by
      by_contra! hj
      have hmono : remainingWeight n (completed n H) ≤ remainingWeight n (J n ω) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg (Nat.cast_le.mpr hj.le)) (by positivity))
      exact ht.not_ge ((sub_nonneg.mp (remainingWeight_sub_r_bounds n hH).1).trans
        (hmono.trans ((le_div_iff₀' hs).mpr (hn ω))))
    apply max_eq_left
    apply sub_nonpos.mpr
    unfold Z
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (hcut n ω _ _ hω hj).le hs.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hn ω) (div_pos (half_pos hε) hD).le).trans_eq
      (mul_div_cancel₀ _ hD.ne')
  obtain ⟨hmem,hl⟩ := clearance_lp S hrev hb (lt_add_one b) hmY (add_nonneg hB hB) hY he p hp
  filter_upwards [hl.eventually_lt_const (half_pos hε)] with n hn
  have hc : MemLp (fun _ => ε/2) p (runLaw M.toSamplerData n) := memLp_const _
  refine (lpNorm_mono_real ((hmem n).add hc) (fun ω =>
    sub_le_iff_le_add.mp (le_max_right (0:ℝ) (‖Z n ω‖ - ε/2)))).trans_lt ?_
  apply (lpNorm_add_le (hmem n) (by exact_mod_cast hp)).trans_lt
  rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,
    Real.norm_of_nonneg (half_pos hε).le]
  exact (add_lt_add_left hn _).trans_eq (add_halves ε)

theorem infiniteTotal_stopped_root_lp (hrev : S.Reversible) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ B) (ho : VanishingOscillation M f) (hδ : ∀ n, 0 < δ n)
    (hD : 0 < D) (hd : ∀ᶠ n in atTop, Real.sqrt (population n) * δ n ≤ D)
    (p : ℕ) (hp : 0 < p) :
    let Z := fun n ω => Real.sqrt (population n) *
      (infiniteTotal S f n ω - gridTotal S f n ω (S.stopIndex n ω (δ n)))
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  refine infiniteTotal_index_root_lp S hrev hf bf ho (fun n => S.measurable_stopIndex n (hδ n))
    hD ?_ p hp
  filter_upwards [hd] with n hn
  intro ω
  rw [← PositivePayoff.likelihood_index S (hδ n)]
  exact (mul_le_mul_of_nonneg_left (weight_le S (hδ n) n ω) (Real.sqrt_nonneg _)).trans hn

/-- For the actual smooth likelihood, O(N⁻¹ᐟ²) tolerances suffice for
root-population equivalence in every positive integer Lᵖ. -/
theorem infiniteTotal_evidence_root_lp (hrev : S.Reversible) (hδ : ∀ n, 0 < δ n)
    (hD : 0 < D) (hd : ∀ᶠ n in atTop, Real.sqrt (population n) * δ n ≤ D)
    (p : ℕ) (hp : 0 < p) :
    let Z := fun n ω => Real.sqrt (population n) *
      (infiniteTotal S M.likelihood n ω - S.stoppedTotal (hδ n) n ω)
    (∀ n, MemLp (Z n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (Z n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
  infiniteTotal_stopped_root_lp S hrev M.toSamplerData.likelihood_measurable
    (PositivePayoff.likelihood M).bounded (likelihood_oscillation M) hδ hD hd p hp

end ParticleReview.Shrinking
