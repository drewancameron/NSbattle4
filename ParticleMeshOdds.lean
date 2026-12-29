module

public import ParticleMeshExponent
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Fixed-prefix odds and their Laplace exponent

For a finite prefix `[0,J]` the terminal odds `exp (u * exp (-J)) - 1` are
transported back to time `t` by the holding probabilities. These results are
deterministic. As `J → ∞` the odds converge to `u * meshScale M x t` and
the finite-prefix exponent converges to `meshExponent M x u`. No statement
about the particle rows is made here. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

/-- Odds at time `t` for the prefix ending at `J`. -/
def meshOdds (u J t : ℝ) : ℝ :=
  (exp (u * exp (-J)) - 1) * exp (∫ s in Ioo t J, rareHolding M s x)

/-- The loss `odds / (1 + odds)` on the prefix ending at `J`. -/
def meshOddsLoss (u J t : ℝ) : ℝ := meshOdds M x u J t / (1 + meshOdds M x u J t)

/-- The Laplace exponent per unit of rescaled rank on the prefix ending at `J`. -/
def meshOddsExponent (u J : ℝ) : ℝ := meshOddsLoss M x u J 0 +
  ∫ s in Ioo 0 J, exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s

theorem meshOdds_exp_sub_one_le (y : ℝ) : exp y - 1 ≤ y * exp y := by
  have h1 : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos y).le
  nlinarith [h3, exp_pos y]

theorem meshOdds_scale_pos (t : ℝ) : 0 < meshScale M x t := exp_pos _

theorem meshOdds_integral_eq {t J : ℝ} (h : t ≤ J) :
    ∫ s in Ioo t J, rareHolding M s x =
      (J - t) - ∫ s in Ioo t J, 1 - rareHolding M s x := by
  have hm : Measurable (fun v => rareHolding M v x) :=
    (measurable_rareHolding M).of_uncurry_right
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo t J) :=
    (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hi : IntegrableOn (fun v => rareHolding M v x) (Ioo t J) :=
    Integrable.mono' hc hm.aestronglyMeasurable (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (rareHolding_mem_Icc M v x).1]
      exact (rareHolding_mem_Icc M v x).2)
  have h1 : ∫ s in Ioo t J, 1 - rareHolding M s x =
      (∫ _ in Ioo t J, (1:ℝ)) - ∫ s in Ioo t J, rareHolding M s x := integral_sub hc hi
  have h2 : ∫ _ in Ioo t J, (1:ℝ) = J - t := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
    simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  rw [h2] at h1
  linarith

theorem meshOdds_eq {u t J : ℝ} (h : t ≤ J) :
    meshOdds M x u J t = (exp (u * exp (-J)) - 1) * exp J *
      exp (-t - ∫ s in Ioo t J, 1 - rareHolding M s x) := by
  rw [meshOdds, meshOdds_integral_eq M x h, mul_assoc, ← exp_add]
  congr 2
  ring

theorem meshOdds_nonneg {u : ℝ} (hu : 0 ≤ u) (J t : ℝ) : 0 ≤ meshOdds M x u J t :=
  mul_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hu (exp_pos _).le))) (exp_pos _).le

/-- One integrable envelope for every prefix. -/
theorem meshOdds_le {u t J : ℝ} (hu : 0 ≤ u) (hJ : 0 ≤ J) (h : t ≤ J) :
    meshOdds M x u J t ≤ u * exp u * exp (-t) := by
  have hL : 0 ≤ ∫ s in Ioo t J, 1 - rareHolding M s x :=
    integral_nonneg fun s => sub_nonneg.mpr (rareHolding_mem_Icc M s x).2
  have hy : u * exp (-J) ≤ u :=
    mul_le_of_le_one_right hu (exp_le_one_iff.mpr (neg_nonpos.mpr hJ))
  have h4 : exp (-J) * exp J = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h1 : (exp (u * exp (-J)) - 1) * exp J ≤ u * exp u :=
    calc (exp (u * exp (-J)) - 1) * exp J
        ≤ (u * exp (-J) * exp (u * exp (-J))) * exp J :=
          mul_le_mul_of_nonneg_right (meshOdds_exp_sub_one_le _) (exp_pos _).le
      _ = u * exp (u * exp (-J)) * (exp (-J) * exp J) := by ring
      _ = u * exp (u * exp (-J)) := by rw [h4, mul_one]
      _ ≤ u * exp u := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hy) hu
  rw [meshOdds_eq M x h]
  exact mul_le_mul h1 (exp_le_exp.mpr (by linarith)) (exp_pos _).le
    (mul_nonneg hu (exp_pos _).le)

theorem meshOdds_prefactor_tendsto (u : ℝ) :
    Tendsto (fun J : ℝ => (exp (u * exp (-J)) - 1) * exp J) atTop (𝓝 u) := by
  have h0 : Tendsto (fun J : ℝ => exp (-J)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun J : ℝ => exp (u * exp (-J))) atTop (𝓝 (exp (u * 0))) :=
    (Real.continuous_exp.tendsto _).comp (h0.const_mul u)
  rw [mul_zero, exp_zero] at h1
  have hup : Tendsto (fun J : ℝ => u * exp (u * exp (-J))) atTop (𝓝 (u * 1)) :=
    h1.const_mul u
  rw [mul_one] at hup
  have h4 (J : ℝ) : exp (-J) * exp J = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun J => ?_) (fun J => ?_)
  · show u ≤ (exp (u * exp (-J)) - 1) * exp J
    have h2 := add_one_le_exp (u * exp (-J))
    calc u = u * (exp (-J) * exp J) := by rw [h4, mul_one]
      _ = u * exp (-J) * exp J := by ring
      _ ≤ (exp (u * exp (-J)) - 1) * exp J :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_pos J).le
  · show (exp (u * exp (-J)) - 1) * exp J ≤ u * exp (u * exp (-J))
    calc (exp (u * exp (-J)) - 1) * exp J
        ≤ u * exp (-J) * exp (u * exp (-J)) * exp J :=
          mul_le_mul_of_nonneg_right (meshOdds_exp_sub_one_le _) (exp_pos J).le
      _ = u * exp (u * exp (-J)) * (exp (-J) * exp J) := by ring
      _ = u * exp (u * exp (-J)) := by rw [h4, mul_one]

/-- The odds at a fixed time converge as the prefix grows. -/
theorem meshOdds_tendsto (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun J => meshOdds M x u J t) atTop (𝓝 (u * meshScale M x t)) := by
  have hL : Tendsto (fun J : ℝ => ∫ s in Ioo t J, 1 - rareHolding M s x) atTop
      (𝓝 (∫ s in Ioi t, 1 - rareHolding M s x)) := by
    refine (intervalIntegral_tendsto_integral_Ioi t
      (integrableOn_rareLoss M (rareHolding_tail M) x ht) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop t] with J hJ
    show ∫ s in t..J, 1 - rareHolding M s x = _
    rw [intervalIntegral.integral_of_le hJ, integral_Ioc_eq_integral_Ioo]
  have hE : Tendsto (fun J : ℝ => exp (-t - ∫ s in Ioo t J, 1 - rareHolding M s x)) atTop
      (𝓝 (meshScale M x t)) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub hL)
  refine ((meshOdds_prefactor_tendsto u).mul hE).congr' ?_
  filter_upwards [eventually_ge_atTop t] with J hJ
  exact (meshOdds_eq M x hJ).symm

theorem meshOdds_tendsto_nat (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun J : ℕ => meshOdds M x u J t) atTop (𝓝 (u * meshScale M x t)) :=
  (meshOdds_tendsto M x u ht).comp tendsto_natCast_atTop_atTop

theorem meshOdds_measurable (u J : ℝ) : Measurable (fun t => meshOdds M x u J t) := by
  have hm : Measurable (fun v => rareHolding M v x) :=
    (measurable_rareHolding M).of_uncurry_right
  have hs : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < J} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hg : Measurable (fun q : ℝ × ℝ =>
      (Ioo q.1 J).indicator (fun v => rareHolding M v x) q.2) := by
    simp only [indicator, mem_Ioo]
    exact Measurable.ite hs (hm.comp measurable_snd) measurable_const
  have hi : Measurable (fun t => ∫ v in Ioo t J, rareHolding M v x) := by
    simp_rw [← integral_indicator measurableSet_Ioo]
    exact hg.stronglyMeasurable.integral_prod_right'.measurable
  unfold meshOdds
  exact measurable_const.mul (Real.measurable_exp.comp hi)

theorem meshOddsLoss_measurable (u J : ℝ) : Measurable (fun t => meshOddsLoss M x u J t) := by
  unfold meshOddsLoss
  exact (meshOdds_measurable M x u J).div (measurable_const.add (meshOdds_measurable M x u J))

theorem meshOddsLoss_nonneg {u : ℝ} (hu : 0 ≤ u) (J t : ℝ) : 0 ≤ meshOddsLoss M x u J t :=
  div_nonneg (meshOdds_nonneg M x hu J t) (by linarith [meshOdds_nonneg M x hu J t])

theorem meshOddsLoss_le_odds {u : ℝ} (hu : 0 ≤ u) (J t : ℝ) :
    meshOddsLoss M x u J t ≤ meshOdds M x u J t :=
  div_le_self (meshOdds_nonneg M x hu J t) (by linarith [meshOdds_nonneg M x hu J t])

theorem meshOddsLoss_le_one {u : ℝ} (hu : 0 ≤ u) (J t : ℝ) : meshOddsLoss M x u J t ≤ 1 :=
  div_le_one_of_le₀ (by linarith [meshOdds_nonneg M x hu J t])
    (by linarith [meshOdds_nonneg M x hu J t])

/-- The loss at a fixed time converges to `meshLoss`. -/
theorem meshOddsLoss_tendsto {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    Tendsto (fun J => meshOddsLoss M x u J t) atTop (𝓝 (meshLoss M x u t)) := by
  have h := meshOdds_tendsto M x u ht
  exact h.div (tendsto_const_nhds.add h)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu (meshOdds_scale_pos M x t).le)).ne'

/-- Dominated convergence for the finite-prefix exponent. -/
theorem meshOddsExponent_tendsto {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun J => meshOddsExponent M x u J) atTop (𝓝 (meshExponent M x u)) := by
  obtain ⟨C, hC0, hC⟩ := rareHolding_tail M
  have hm : Measurable (fun v => rareHolding M v x) :=
    (measurable_rareHolding M).of_uncurry_right
  let F (J s : ℝ) := (Ioo 0 J).indicator
    (fun s => exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s) s
  have he (J : ℝ) :
      ∫ s in Ioo 0 J, exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s =
        ∫ s in Ioi (0:ℝ), F J s := by
    unfold F
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  have hI : Tendsto (fun J => ∫ s in Ioi (0:ℝ), F J s) atTop
      (𝓝 (∫ s in Ioi (0:ℝ), exp s * (1 - rareHolding M s x) * meshLoss M x u s)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun s => C * (u * exp u) * exp (-s))
    · refine Eventually.of_forall fun J => ?_
      have hF : Measurable
          (fun s => exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s) :=
        (Real.measurable_exp.mul (measurable_const.sub hm)).mul
          (meshOddsLoss_measurable M x u J)
      exact (hF.indicator measurableSet_Ioo).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with J hJ
      refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Ioo 0 J
      · have hnn : 0 ≤ exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s :=
          mul_nonneg (mul_nonneg (exp_pos s).le
            (sub_nonneg.mpr (rareHolding_mem_Icc M s x).2)) (meshOddsLoss_nonneg M x hu J s)
        have hA : exp s * (1 - rareHolding M s x) ≤ C := by
          have h1 := mul_le_mul_of_nonneg_left (hC s hs.1.le x) (exp_pos s).le
          have h2 : exp s * (C * r s) = C := by
            rw [r, mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
          linarith
        have hB : meshOddsLoss M x u J s ≤ u * exp u * exp (-s) :=
          (meshOddsLoss_le_odds M x hu J s).trans (meshOdds_le M x hu hJ hs.2.le)
        rw [show F J s = exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s from
          indicator_of_mem hs _, Real.norm_eq_abs, abs_of_nonneg hnn]
        calc exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s
            ≤ C * (u * exp u * exp (-s)) :=
              mul_le_mul hA hB (meshOddsLoss_nonneg M x hu J s) hC0
          _ = C * (u * exp u) * exp (-s) := by ring
      · rw [show F J s = 0 from indicator_of_notMem hs _, norm_zero]
        exact mul_nonneg (mul_nonneg hC0 (mul_nonneg hu (exp_pos _).le)) (exp_pos _).le
    · exact Integrable.const_mul (integrableOn_exp_neg_Ioi 0) _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      apply ((meshOddsLoss_tendsto M x hu (le_of_lt hs)).const_mul
        (exp s * (1 - rareHolding M s x))).congr'
      filter_upwards [eventually_gt_atTop s] with J hJ
      exact (indicator_of_mem (show s ∈ Ioo 0 J from ⟨hs, hJ⟩)
        (fun s => exp s * (1 - rareHolding M s x) * meshOddsLoss M x u J s)).symm
  unfold meshExponent
  refine Tendsto.congr (fun J => ?_) ((meshOddsLoss_tendsto M x hu le_rfl).add hI)
  show meshOddsLoss M x u J 0 + ∫ s in Ioi (0:ℝ), F J s = meshOddsExponent M x u J
  rw [meshOddsExponent, he]

theorem meshOddsExponent_tendsto_nat {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun J : ℕ => meshOddsExponent M x u J) atTop (𝓝 (meshExponent M x u)) :=
  (meshOddsExponent_tendsto M x hu).comp tendsto_natCast_atTop_atTop

end ParticleReview.Shrinking
