module

public import ParticleMixDeadline
import StoppingPath
import InitialObservationCLT

/-! # Posterior averages of marks bounded only after likelihood weighting

The ratio reduction accepts weak convergence alone for the effective
total. In the bounded application below, the posterior mark `u` may be unbounded. Only the weighted mark `L * u`
is bounded. The report is the exact completed ratio on the target row,
with value zero at a zero denominator. Its centre is `π(L u) / π(L)`.

The centred effective mark `L (u - c) / π(L)` is bounded and has prior mean
zero. Its completed total and the total of `L` use the same stopped index on
the same stream. The denominator is consistent by its own root-population
law. Outside the event where the denominator falls below half its limit the
ratio error is exactly the effective total times a factor tending to one.
The zero fallback lies inside that event.

Only the weak Gaussian limit is asserted. No moment of the ratio is claimed
because the ratio is not bounded under these hypotheses. One variance serves
every eligible selector, the uncapped first strict hit and every finite
search whose deadlines eventually exceed the crossing by a fixed margin. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set

namespace ParticleReview.Mix

/-- A root-population weak limit implies consistency on the unscaled rows.
The rows and their laws are arbitrary. -/
theorem consistent_of_clt {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {X : ∀ n, Ω n → ℝ} {W : A → ℝ} {x : ℝ}
    (hw : TendstoInDistribution (fun n ω => Real.sqrt (population n) * (X n ω - x))
      atTop W μ ν) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ε ≤ |X n ω - x|}) atTop (𝓝 0) := by
  let b (n : ℕ) := 1 / Real.sqrt (population n)
  have hb : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | η ≤ |(fun (_ : Ω n) => b n) ω - 0|}) atTop (𝓝 0) := by
    intro η hη
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_quadrature_error_bound.eventually_lt_const hη] with n hn
    have hsmall : ¬ η ≤ |b n| := by
      rw [abs_of_nonneg (show 0 ≤ b n by dsimp [b]; positivity)]
      exact hn.not_ge
    simp [hsmall]
  have h := continuous_comp_slutsky_rows (g := fun z : ℝ × ℝ => z.2 * |z.1|)
    (by fun_prop) hw (fun n => measurable_const (a := b n)) hb
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_Ici (a := ε))
  simp only [ProbabilityMeasure.coe_mk, zero_mul, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' _ measurableSet_Ici,
    Set.indicator_of_notMem (show (0 : ℝ) ∉ Ici ε from not_le.mpr hε)] at hi
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  convert hi using 2
  funext n
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ici]
  have hN : 0 < population n := by unfold population; positivity
  congr 1
  ext ω
  simp only [mem_preimage, mem_Ici, mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), b,
    one_div, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hN).ne']

end ParticleReview.Mix

namespace ParticleReview.Menu.Lift
variable {d : ℕ} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E}
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}

section Algebra
variable (D : Lift M π z K) (C : Selector E ι)

/-- The completed total on the target row is linear in the mark at every
event index on every stream. -/
theorem targetTotal_linear_pair (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ)
    (f g : E → ℝ) (a b : ℝ) :
    D.targetTotal C n ζ k (fun x => a * f x + b * g x) =
      a * D.targetTotal C n ζ k f + b * D.targetTotal C n ζ k g := by
  have h (w : ℝ) (x : E) : w * (a * f x + b * g x) =
      a * (w * f x) + b * (w * g x) := by ring
  simp only [targetTotal, targetDeadSum, targetLiveMean, h, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- With a nonzero denominator the ratio error is the total of the centred
effective mark times the inverse relative denominator. No bound on either
mark is used. -/
theorem targetPosterior_sub (f u : E → ℝ) (c : ℝ) {w : ℝ} (hw : w ≠ 0)
    {n : ℕ} {ζ : TargetNoise M E n} {k : ℕ} (h : D.targetTotal C n ζ k f ≠ 0) :
    D.targetPosterior C f u n ζ k - c =
      D.targetTotal C n ζ k (fun x => f x * (u x - c) / w) *
        (w * (D.targetTotal C n ζ k f)⁻¹) := by
  have he : (fun x => f x * (u x - c) / w) =
      fun x => w⁻¹ * (f x * u x) + (-c / w) * f x := by
    funext x
    ring
  rw [he, D.targetTotal_linear_pair C, D.targetPosterior_eq_div C]
  field_simp
  ring

end Algebra

variable [MeasurableEq E] [IsProbabilityMeasure π]
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B : ℝ}

omit [MeasurableEq E] [D.Stable] [D.Controlled] in
/-- Ratio law at one measurable index from a weak law of the effective total
and the report of the denominator at that index. The effective mark is
`g = L (u - c) / w` for the limit `w > 0` of the denominator. The numerator
needs no moment limit. The variance of the denominator plays no role. -/
theorem weak_weighted_ratio (C : Selector E ι) {g : E → ℝ} {c w V W : ℝ}
    (hL : Measurable L) (hu : Measurable u) (hw : 0 < w)
    (hg : g = fun y => L y * (u y - c) / w)
    (J : ∀ n, TargetNoise M E n → ℕ) (hJ : ∀ n, Measurable (J n))
    (hgm : ∀ n, Measurable (fun ζ => D.targetTotal C n ζ (J n ζ) g))
    (hgw : TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
      D.targetTotal C n ζ (J n ζ) g) atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal))
    (denominator : Mix.Report (targetLaw M π)
      (fun n ζ => D.targetTotal C n ζ (J n ζ) L) w W) :
    TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
      (D.targetPosterior C L u n ζ (J n ζ) - c))
      atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨hlm, hlw, -, -⟩ := denominator
  have hd := Mix.consistent_of_clt hlw
  have hc : Continuous (fun p : ℝ × ℝ => p.1 * (w / max p.2 (w / 2))) :=
    continuous_fst.mul (continuous_const.div (continuous_snd.max continuous_const)
      (fun _ => (lt_max_of_lt_right (half_pos hw)).ne'))
  have h := continuous_comp_slutsky_rows hc hgw hlm hd
  have he : w / max w (w / 2) = 1 := by
    rw [max_eq_left (by linarith), div_self hw.ne']
  simp only [he, mul_one] at h
  apply tendstoInDistribution_of_row_perturbation h
    (fun n => ((D.measurable_targetPosterior_index C hL hu (hJ n)).sub_const _).const_mul _)
    (fun n => ((hgm n).const_mul _).mul
      (measurable_const.div ((hlm n).max measurable_const)))
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd (w / 2) (half_pos hw))
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ζ hζ
  by_contra hlt
  have hlt : |D.targetTotal C n ζ (J n ζ) L - w| < w / 2 := not_le.mp hlt
  have hlow : w / 2 < D.targetTotal C n ζ (J n ζ) L := by
    have := (abs_lt.mp hlt).1
    linarith
  have hden : D.targetTotal C n ζ (J n ζ) L ≠ 0 := ((half_pos hw).trans hlow).ne'
  change ε ≤ ‖Real.sqrt (population n) * (D.targetPosterior C L u n ζ (J n ζ) - c) -
    Real.sqrt (population n) * D.targetTotal C n ζ (J n ζ) g *
      (w / max (D.targetTotal C n ζ (J n ζ) L) (w / 2))‖ at hζ
  rw [D.targetPosterior_sub C L u c hw.ne' hden, max_eq_left hlow.le, hg, div_eq_mul_inv w,
    ← mul_assoc, sub_self, norm_zero] at hζ
  exact hε.not_ge hζ

omit [MeasurableEq E] [D.Stable] [D.Controlled] in
/-- Ratio law at one measurable index from the two total laws at that index.
The effective mark is `g = L (u - c) / w` for the limit `w > 0` of the
denominator. The variance of the denominator plays no role. -/
theorem weighted_ratio_of_totals (C : Selector E ι) {g : E → ℝ} {c w V W : ℝ}
    (hL : Measurable L) (hu : Measurable u) (hw : 0 < w)
    (hg : g = fun y => L y * (u y - c) / w)
    (J : ∀ n, TargetNoise M E n → ℕ) (hJ : ∀ n, Measurable (J n))
    (contrast : Mix.Report (targetLaw M π)
      (fun n ζ => D.targetTotal C n ζ (J n ζ) g) 0 V)
    (denominator : Mix.Report (targetLaw M π)
      (fun n ζ => D.targetTotal C n ζ (J n ζ) L) w W) :
    TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
      (D.targetPosterior C L u n ζ (J n ζ) - c))
      atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) := by
  obtain ⟨hgm, hgw, -, -⟩ := contrast
  simp only [sub_zero] at hgw
  exact weak_weighted_ratio C hL hu hw hg J hJ hgm hgw denominator

namespace Stopped

/-- Weak Gaussian law for the posterior average of a possibly unbounded
mark whose likelihood-weighted version is bounded. The report is the actual
completed ratio with zero fallback, centred at `π(L u) / π(L)`. One variance
serves every eligible selector at the uncapped first strict hit and at every
finite search with deadlines eventually past the crossing by a fixed margin.
No moment limit is asserted. -/
theorem weighted_posterior (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |L y * u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
          (D.targetPosterior C L u n ζ (J n ζ) - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
          atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal)
      R (D.targetIndex C L δ) ∧ ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        R (fun n => D.deadlineIndex C L δ (H n) n) := by
  obtain ⟨U, bu⟩ := bu
  let w := ∫ y, L y ∂π
  let c := (∫ y, L y * u y ∂π) / w
  let g := fun y => L y * (u y - c) / w
  have hw : 0 < w := hm
  have hg : Measurable g := (hL.mul (hu.sub_const _)).div_const _
  have bg (y : E) : |g y| ≤ (U + B * |c|) / w := by
    rw [show g y = (L y * u y - L y * c) / w by simp only [g]; ring, abs_div, abs_of_pos hw]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (bu y) ?_)) hw.le
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
  have hzero : (∫ y, g y ∂π) = 0 := by
    have hi : Integrable L π := Integrable.of_bound hL.aestronglyMeasurable B (ae_of_all _ hb)
    have hj : Integrable (fun y => L y * u y) π :=
      Integrable.of_bound (hL.mul hu).aestronglyMeasurable U (ae_of_all _ bu)
    simp only [g, mul_sub]
    rw [integral_div, integral_sub hj (hi.mul_const _), integral_mul_const]
    change ((_ - w * c) / w) = 0
    unfold c
    rw [mul_div_cancel₀ _ hw.ne', sub_self, zero_div]
  obtain ⟨V, hV, contrast⟩ := h.total_deadline hL h0 hb hδ hg ⟨_, bg⟩
  obtain ⟨W, -, denominator⟩ := h.total_deadline hL h0 hb hδ hL ⟨B, hb⟩
  refine ⟨V, hV, fun C hC => ?_⟩
  obtain ⟨c1, c2⟩ := contrast C hC
  obtain ⟨d1, d2⟩ := denominator C hC
  rw [hzero] at c1 c2
  exact ⟨weighted_ratio_of_totals C hL hu hw rfl _ (D.measurable_targetIndex C hL δ) c1 d1,
    fun H hH => weighted_ratio_of_totals C hL hu hw rfl _
      (fun n => D.measurable_deadlineIndex C hL δ (H n) n) (c2 H hH) (d2 H hH)⟩

end Stopped
end ParticleReview.Menu.Lift
