module

public import ParticleLateLive
public import ParticleLateStopBracket

/-! # A deterministic comparison between the physical and fluid live means

Use a centered likelihood mark on a larger cut A containing the live cloud.
Its integral on the deterministic crossing cut is zero. The discrepancy in
assigned remaining mass then enters multiplied by the oscillation B.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {t A B : ℝ}

theorem peak_mean_bound (ht : 0 ≤ t) (ha : r t ≤ A)
    (h : ∀ x, M.mass x < A → 1-B ≤ M.likelihood x) :
    1-B ≤ fluidLiveMean M t M.likelihood ∧ fluidLiveMean M t M.likelihood ≤ 1 := by
  have hr : 0 < r t := Real.exp_pos _
  have hh := (le_abs_self _).trans (abs_fluidLiveMean M ht (PositivePayoff.likelihood M).bounded)
  refine ⟨?_,hh⟩
  rw [fluidLiveMean_eq_setIntegral, le_div_iff₀ hr, mul_comm]
  have hp := prior_mass_cut M (show r t ∈ Icc (0:ℝ) 1 from
    ⟨hr.le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩)
  calc
    _ = ∫ _ in {x | M.mass x < r t}, 1-B ∂M.prior := by
      rw [setIntegral_const,smul_eq_mul,hp]
    _ ≤ _ := setIntegral_mono_on integrableOn_const M.integrable_likelihood.integrableOn
        (measurableSet_lt M.measurable_mass measurable_const)
        (fun x hx => h x ((show M.mass x < r t from hx).trans_le ha))

/-- The mark may depend on the deterministic crossing and on the row,
but is chosen before sampling. -/
theorem peak_mark (ht : 0 ≤ t) (ha : r t ≤ A) (hb : 0 < B)
    (h : ∀ x, M.mass x < A → 1-B ≤ M.likelihood x) :
    ∃ g : Point d → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, cutTest M (r t) g x ∂M.prior) = 0 ∧
      ∀ x, M.mass x < A → g x = (M.likelihood x - fluidLiveMean M t M.likelihood) / B := by
  let m := fluidLiveMean M t M.likelihood
  let g := cutTest M A (fun x => (M.likelihood x - m) / B)
  have he (x : Point d) (hx : M.mass x < A) : g x = (M.likelihood x - m) / B :=
    ite_eq_left hx
  have hm : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  refine ⟨g,Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((hm.sub_const _).div_const _) measurable_const,?_,?_,he⟩
  · intro x
    by_cases hx : M.mass x < A
    · rw [he x hx, abs_div,abs_of_pos hb, div_le_iff₀ hb,one_mul]
      obtain ⟨hl,hu⟩ := peak_mean_bound ht ha h
      unfold m
      exact abs_le.mpr ⟨by linarith [h x hx],by linarith [M.likelihood_le_one x]⟩
    · simp [g,cutTest,hx]
  · have hr : 0 < r t := Real.exp_pos _
    have hp := prior_mass_cut M (show r t ∈ Icc (0:ℝ) 1 from
      ⟨hr.le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩)
    have hs := measurableSet_lt M.measurable_mass (measurable_const (a := r t))
    change (∫ x, {x | M.mass x < r t}.indicator g x ∂M.prior) = 0
    rw [integral_indicator hs, setIntegral_congr_fun hs
      (show EqOn g (fun x => (M.likelihood x - m)/B) {x | M.mass x < r t} from
        fun x hx => he x ((show M.mass x < r t from hx).trans_le ha)),
      integral_div, integral_sub M.integrable_likelihood.integrableOn (integrable_const _),
      setIntegral_const, smul_eq_mul,hp]
    unfold m
    rw [fluidLiveMean_eq_setIntegral,mul_div_cancel₀ _ hr.ne',sub_self,zero_div]

theorem peak_live_deviation (S : RefreshSchedule M) {g : Point d → ℝ}
    {n k : ℕ} {ω : Noise M.toSamplerData n} (hb : 0 < B) (bg : ∀ x, |g x| ≤ 1)
    (he : ∀ x, M.mass x < A → g x = (M.likelihood x - fluidLiveMean M t M.likelihood) / B)
    (hq : S.currentMass n ω k < A) :
    let L := S.liveMean n ω k M.likelihood
    let m := fluidLiveMean M t M.likelihood
    let v := remainingWeight n k
    |L - m| ≤ B ∧ |v * (L - m)| ≤ B * (|gridTotal S (rankMark M (r t)) n ω k - r t| +
      |r t - v| + |gridTotal S (cutTest M (r t) g) n ω k|) := by
  intro L m v
  have hr : S.liveMean n ω k g = (L-m) / B := by
    have hx i := he _ ((S.mass_live_le_currentMass n ω k i).trans_lt hq)
    unfold L m
    simp only [RefreshSchedule.liveMean,hx,← Finset.sum_div,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ, Label, Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  have hu := abs_liveMean S bg n ω k
  rw [hr,abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul] at hu
  refine ⟨hu,?_⟩
  have h := live_cut_total_le S bg n k ω (r t)
  have hl := (abs_sub_le (v * S.liveMean n ω k g)
    (gridTotal S (cutTest M (r t) g) n ω k) 0).trans
    (add_le_add (h.trans (abs_sub_le _ (r t) v)) le_rfl)
  rw [hr, sub_zero, sub_zero,← mul_div_assoc,abs_div,abs_of_pos hb,div_le_iff₀' hb] at hl
  exact hl

/-- Here b is the target remaining fraction, R is root population,
X uses the observed live mean and Y uses its deterministic counterpart. -/
theorem stop_deviation_algebra {a b v R X Y L m Z D : ℝ}
    (hb : 0 < b) (hv : 0 < v) (hv' : v ≤ b)
    (hm : 1/2 ≤ m) (hR : 0 < R) (hD : 0 < D) (hB : 0 < B) (hB' : B ≤ 1/4)
    (ha : a*m = b*Z) (hx : b*X = v*L) (hy : b*Y = v*m)
    (hZ : b * R * |X-Z| ≤ D) (hl : |L-m| ≤ B)
    (hc : R * |v * (L-m)| ≤ B * (D + R * |a-v| + D)) :
    (2 * b + D/R) * (R * |X-Y|) ≤ 17 * B * D := by
  have hdiff : b * |X-Y| = |v * (L-m)| := by
    rw [← abs_of_pos hb, ← abs_mul,mul_sub,hx,hy,mul_sub]
  have hsmall : |X-Y| ≤ B := by
    apply le_of_mul_le_mul_left _ hb
    rw [hdiff,abs_mul,abs_of_pos hv]
    exact mul_le_mul hv' hl (abs_nonneg _) hb.le
  have hvd : R * |a-v| ≤ 2 * (D + b * R * |X-Y|) := by
    have hmu : |a-v| * m = b * |Z-Y| := by
      rw [← abs_of_pos (show 0 < m by linarith), ← abs_mul,
        sub_mul,ha,← hy,← mul_sub,abs_mul,abs_of_pos hb]
    have h1 := mul_le_mul_of_nonneg_left hm (abs_nonneg (a-v))
    rw [hmu] at h1
    have h2 := abs_sub_le Z X Y
    rw [abs_sub_comm Z X] at h2
    linarith only [mul_le_mul_of_nonneg_left h1 hR.le,
      mul_le_mul_of_nonneg_left h2 (mul_pos hR hb).le,
      hZ]
  rw [← hdiff] at hc
  have h3 := mul_le_mul_of_nonneg_right hB' (show 0 ≤ b * R * |X-Y| by positivity)
  rw [add_mul,← mul_assoc (D/R),div_mul_cancel₀ D hR.ne']
  linarith only [hc,mul_le_mul_of_nonneg_left hvd hB.le,h3,
    mul_le_mul_of_nonneg_left hsmall hD.le]

end ParticleReview.Shrinking
