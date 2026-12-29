module

public import ParticleLateTransferChar

/-! # CLT and actual variance from fixed-time approximations

The double limit of the row L² errors suffices to construct a limiting
variance. The row means, actual variances and laws then converge at the
same scale as for a fixed horizon.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {f : Point d → ℝ} {B : ℝ}
  {Y : ∀ n, Noise M.toSamplerData n → ℝ}

theorem LateApprox.clt (h : LateApprox S f Y) (hrev : S.Reversible)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ Tendsto (fun l : ℕ => scheduledTotalVariance S l f) atTop (𝓝 V) ∧
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (Y n ω - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 V.toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - ∫ x, f x ∂M.prior)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n))
      atTop (𝓝 V) := by
  let X := fun n ω => Real.sqrt (population n) * (Y n ω - ∫ x, f x ∂M.prior)
  let Z := fun (l : ℕ) n ω =>
    Real.sqrt (population n) * (totalAt S l f n ω - ∫ x, f x ∂M.prior)
  let v := fun l : ℕ => scheduledTotalVariance S l f
  have hZ l := fixedTotal_law S hrev hf bf l
  have hm n : Measurable (X n) := ((h.1 n).sub_const _).const_mul _
  have hm' l n : Measurable (Z l n) :=
    ((measurable_totalAt S l hf n).sub_const _).const_mul _
  have hx n : MemLp (X n) 2 (runLaw M.toSamplerData n) :=
    ((h.2.1 n).sub (memLp_const _)).const_mul _
  have hz l n : MemLp (Z l n) 2 (runLaw M.toSamplerData n) := (hZ l).2.2.1 n
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      lpNorm (X n - Z l n) 2 (runLaw M.toSamplerData n) ≤ ε := by
    intro ε hε
    filter_upwards [h.2.2 ε hε] with l hl
    filter_upwards [hl] with n hn
    have he : X n - Z l n = fun ω => Real.sqrt (population n) * (Y n ω - totalAt S l f n ω) := by
      funext ω
      rw [Pi.sub_apply]
      unfold X Z
      rw [← mul_sub,sub_sub_sub_cancel_right]
    rwa [he]
  obtain ⟨s,hxnorm,hs⟩ := late_limits (X := fun n => lpNorm (X n) 2 (runLaw M.toSamplerData n))
    (fun l => (hZ l).2.2.2.2) (by
      intro ε hε
      filter_upwards [hclose ε hε] with l hl
      filter_upwards [hl] with n hn
      change dist (lpNorm (X n) 2 (runLaw M.toSamplerData n))
        (lpNorm (Z l n) 2 (runLaw M.toSamplerData n)) ≤ ε
      rw [Real.dist_eq,abs_le]
      constructor
      · linarith only [lpNorm_le_lpNorm_add_lpNorm_sub (f := Z l n) (hx n) (by norm_num),hn]
      · linarith only [lpNorm_le_lpNorm_add_lpNorm_sub' (f := X n) (hz l n) (by norm_num),hn])
  have hv : Tendsto v atTop (𝓝 (s^2)) :=
    (hs.pow 2).congr fun l => Real.sq_sqrt (hZ l).1
  have hxmean : Tendsto (fun n => ∫ ω, X n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
    refine late_limit (fun l => (hZ l).2.2.2.1) tendsto_const_nhds ?_
    intro ε hε
    filter_upwards [hclose ε hε] with l hl
    filter_upwards [hl] with n hn
    rw [dist_eq_norm,← integral_sub ((hx n).integrable (by norm_num))
      ((hz l n).integrable (by norm_num))]
    exact (norm_integral_le_integral_norm _).trans
      ((late_integral_norm_le ((hx n).sub (hz l n))).trans hn)
  refine ⟨s^2,sq_nonneg _,hv,late_gaussian_limit hm hm' (fun l n => (hx n).sub (hz l n)) hclose
    (fun l => (hZ l).2.1) (fun l => (hZ l).1) hv,?_,?_⟩
  · refine hxmean.congr fun n => ?_
    unfold X
    rw [integral_const_mul,integral_sub ((h.2.1 n).integrable (by norm_num))
      (integrable_const _),integral_const,probReal_univ,one_smul]
  · have hvx := (hxnorm.pow 2).sub (hxmean.pow 2)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero] at hvx
    refine hvx.congr fun n => ?_
    rw [lpNorm_two_sq_eq_integral_sq _ (hm n)]
    change (∫ ω, (X n ^ 2) ω ∂runLaw M.toSamplerData n) -
      (∫ ω, X n ω ∂runLaw M.toSamplerData n)^2 = _
    rw [← variance_eq_sub (hx n)]
    unfold X
    rw [variance_const_mul,variance_sub_const (h.1 n).aestronglyMeasurable,
      Real.sq_sqrt (by unfold population; positivity)]

end ParticleReview.Shrinking
