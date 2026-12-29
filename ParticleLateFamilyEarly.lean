module

public import ParticleLateFamilyStep
import all ParticleLateEdgeVisitGrowth
import RefreshDomination

/-! # Historical visits to a strict rank cut

The count includes every founder and every birth through the specified
index. Shift the normalized historical count by the Gaussian move bound
and use the exact survivor denominator to obtain a unit growth exponent.
No correction for ties is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C : ℝ}

private theorem early_record_step (hca : 0 ≤ C*a)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (n j : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    S.recordMean n ω (j+1) g + C*a ≤
      exp (1/(n+1:ℝ)) * (S.recordMean n ω j g + C*a) +
        S.birthInnovation n j g ω / population n := by
  intro S g
  have hN : 0 < population n := by unfold population; positivity
  let X := S.recordMean n ω j g
  have hx : 0 ≤ X := S.recordMean_nonneg n ω j (f := g) (rankMark_nonneg M a)
  have hl : S.liveMean n ω j g ≤ X := by
    unfold X
    rw [S.recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg
      (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) hN.le)
  have hh := (prediction_bound hc n j ω).trans (add_le_add_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hN.le)
      (by positivity : 0 ≤ (n+1:ℝ))) _)
  have he : (population n * X / (n+1:ℝ) + C*a) / population n ≤
      (1 / (n+1:ℝ)) * (X + C*a) := by
    rw [add_div,mul_add,one_div,inv_mul_eq_div,inv_mul_eq_div,div_right_comm,
      mul_div_cancel_left₀ _ hN.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left hca (by positivity)
      (by unfold population; linarith)) _
  rw [S.recordMean_succ]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (1 / (n+1:ℝ))) (add_nonneg hx hca)) _)
  unfold RefreshSchedule.birthInnovation
  rw [sub_div]
  change X + _ + C*a ≤ _ * (X + C*a) + _
  linarith only [(div_le_div_of_nonneg_right hh hN.le).trans he]

private theorem early_record_mean (ha : a ∈ Icc (0:ℝ) 1) (hca : 0 ≤ C*a)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    (n j : ℕ) :
    let S := RefreshSchedule.gaussian M
    (∫ ω, S.recordMean n ω j (rankMark M a) + C*a ∂runLaw M.toSamplerData n) ≤
      (1+C) * a * exp ((j:ℝ)/(n+1)) := by
  intro S
  let g := rankMark M a
  let μ := runLaw M.toSamplerData n
  let W j ω := S.recordMean n ω j g + C*a
  have hg := rankMark_measurable M a
  have bg := rankMark_bound M a
  have hi (j : ℕ) : Integrable (W j) μ :=
    (S.integrable_recordMean n j hg bg).add (integrable_const _)
  induction j with
  | zero =>
    rw [integral_add (S.integrable_recordMean n 0 hg bg) (integrable_const _),
      S.integral_recordMean_zero n hg bg,integral_rankMark M ha,integral_const,probReal_univ,
      one_smul,Nat.cast_zero,zero_div,exp_zero]
    exact le_of_eq (by ring)
  | succ j ih =>
    let X := S.birthInnovation n j g
    have hX : Integrable X μ := S.integrable_birthInnovation n j g hg ⟨1,bg⟩
    have hz : (∫ ω, X ω ∂μ) = 0 := by
      rw [← integral_condExp ((completedFiltration M.toSamplerData n).le j),
        integral_congr_ae (S.condExp_birthInnovation_completed n j g hg ⟨1,bg⟩)]
      simp
    let b := exp (1 / (n+1:ℝ))
    have hb := (hi j).const_mul b
    have hx := hX.div_const (population n)
    refine (integral_mono (hi (j+1)) (hb.add hx) (early_record_step hca hc n j)).trans ?_
    change (∫ ω, b * W j ω + X ω / population n ∂μ) ≤ _
    rw [integral_add hb hx,integral_const_mul,integral_div,hz,zero_div,add_zero]
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq ?_
    rw [Nat.cast_succ,add_div,Real.exp_add]
    ring

theorem gaussian_family_early_mean (M : Model d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n j : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      (∫ ω, ∑ i, familyRecord (.gaussian M) n j i ω (rankMark M a) ∂runLaw M.toSamplerData n) ≤
        D * population n * a * exp ((j:ℝ)/(n+1)) := by
  obtain ⟨C,hC,h⟩ := gaussian_rank_kernel M
  refine ⟨1+C,by positivity,?_⟩
  intro n j a ha
  let S := RefreshSchedule.gaussian M
  have hN : 0 < population n := by unfold population; positivity
  have hca := mul_nonneg hC ha.1
  have hh := early_record_mean ha hca (h a ha) n j
  dsimp only at hh
  rw [integral_add (S.integrable_recordMean n j (rankMark_measurable M a) (rankMark_bound M a))
    (integrable_const _),integral_const,probReal_univ,one_smul] at hh
  have he (ω) : ∑ i, familyRecord S n j i ω (rankMark M a) =
      S.recordMean n ω j (rankMark M a) * population n :=
    (div_eq_iff hN.ne').mp (sum_familyRecord S n j ω _)
  change (∫ ω, ∑ i, familyRecord S n j i ω (rankMark M a) ∂runLaw M.toSamplerData n) ≤ _
  simp_rw [he]
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hca).trans hh) hN.le).trans_eq
    (by ring)

theorem gaussian_family_early (M : Model d) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n j : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 → ∀ {B : ℝ}, 0 < B →
      (runLaw M.toSamplerData n).real {ω |
        B < ∑ i, familyRecord (.gaussian M) n j i ω (rankMark M a)} ≤
        D * population n * a * exp ((j:ℝ)/(n+1)) / B := by
  obtain ⟨D,hD,h⟩ := gaussian_family_early_mean M
  refine ⟨D,hD,?_⟩
  intro n j a ha B hB
  let S := RefreshSchedule.gaussian M
  let X := fun ω => ∑ i, familyRecord S n j i ω (rankMark M a)
  have hx (ω) : 0 ≤ X ω := Finset.sum_nonneg fun i _ =>
    Founder.record_nonneg S (g := rankMark M a) (rankMark_nonneg M a) n j i ω
  have hi : Integrable X (runLaw M.toSamplerData n) := integrable_finsetSum _ fun i _ =>
    (Founder.memLp_record S (rankMark_measurable M a) (rankMark_bound M a) n j i).integrable
      (by norm_num)
  rw [le_div_iff₀' hB]
  have hm : (runLaw M.toSamplerData n).real {ω | B < X ω} ≤
      (runLaw M.toSamplerData n).real {ω | B ≤ X ω} := measureReal_mono fun ω hω => (show B < X ω from hω).le
  exact (mul_le_mul_of_nonneg_left hm hB.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hx) hi B).trans (h n j ha))

end ParticleReview.Shrinking
