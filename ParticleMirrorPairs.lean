module

public import ParticleMirrorOrbit

/-! # Integration over reflection pairs

Start with a constant response on the terminal good ranks. Only pairs
with exactly one terminally good rank and both ranks still active need
a correction. Their larger ranks run from max(a,1-a) to the current
mass. Equality at either endpoint affects no rank integral. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview

variable {b s z : ℝ}

def mirrorBand (b s : ℝ) := Ioo (max (r b) (1-r b)) (r s)

private theorem paired_decomposition (P : ℝ → ℝ → ℝ) (hP : P 0 0 = 0)
    (hsb : s ≤ b) (hz : z ∈ Ioo (0:ℝ) 1) (hn : z ≠ r b) (hn' : 1-z ≠ r b) :
    let E := exp (b-s)
    let L := mirrorLoss b s
    P (mirrorOrbit b s z) (mirrorStep b s z) =
      (Ioo 0 (r b)).indicator (fun _ => P E E) z +
      (mirrorBand b s).indicator (fun y => P (L y) (E - L y)) z +
      (mirrorBand b s).indicator (fun y => P (E - L y) (L y) - P E E) (1-z) := by
  intro E L
  have hr : r b ≤ r s := exp_le_exp.mpr (neg_le_neg hsb)
  have he := mirrorRank_mirrorRank (show z ∈ Ico (0:ℝ) 1 from ⟨hz.1.le,hz.2⟩)
  rw [mirrorRank_of_ne hz.1.ne'] at he
  have h₁ : z ∈ mirrorBand b s ↔ r b < z ∧ 1-z < r b ∧ z < r s := by
    simp only [mirrorBand,mem_Ioo,max_lt_iff]
    constructor <;> rintro ⟨h,k⟩ <;> grind
  have h₂ : 1-z ∈ mirrorBand b s ↔ r b < 1-z ∧ z < r b ∧ 1-z < r s := by
    simp only [mirrorBand,mem_Ioo,max_lt_iff]
    constructor <;> rintro ⟨h,k⟩ <;> grind
  simp only [indicator,h₁,h₂,mem_Ioo,hz.1,true_and,mirrorStep,mirrorOrbit,he,
    mirrorRank_of_ne hz.1.ne',E,L]
  rcases lt_or_gt_of_ne hn with h|h <;> rcases lt_or_gt_of_ne hn' with k|k
  · simp [h,k,h.trans_le hr,k.trans_le hr,h.not_gt,k.not_gt]
  · by_cases hu : 1-z < r s
    · simp [h,k,k.not_gt,h.not_gt,h.trans_le hr,hu]
    · simp [h,k,k.not_gt,h.not_gt,h.trans_le hr,hu,mirrorLoss]
  · by_cases hu : z < r s
    · simp [h,k,h.not_gt,k.not_gt,k.trans_le hr,hu]
    · simp [h,k,h.not_gt,k.not_gt,k.trans_le hr,hu,mirrorLoss,hP]
  · simp [h,k,h.not_gt,k.not_gt,hP]

private theorem mirrorBand_subset (hs : 0 ≤ s) (b : ℝ) :
    mirrorBand b s ⊆ Ioo 0 1 := by
  have hr : r s ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  exact Ioo_subset_Ioo ((exp_pos _).le.trans (le_max_left (r b) (1-r b))) hr

private theorem integrable_loss_test (P : ℝ → ℝ → ℝ)
    (hp : Continuous (Function.uncurry P)) (b s : ℝ) :
    IntegrableOn (fun y => P (mirrorLoss b s y) (exp (b-s) - mirrorLoss b s y))
      (mirrorBand b s) := by
  let g := fun y : ℝ => (exp (b-s) - exp (b+s) * y^2) / 2
  have hc : Continuous (fun y => P (g y) (exp (b-s) - g y)) := by
    have hg : Continuous g := by unfold g; fun_prop
    exact hp.comp (hg.prodMk (continuous_const.sub hg))
  refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
  intro y hy
  simp only [mirrorLoss,ite_eq_left hy.2,g]

theorem mirror_integral (P : ℝ → ℝ → ℝ) (hp : Continuous (Function.uncurry P))
    (hP : P 0 0 = 0) (hs : 0 ≤ s) (hsb : s ≤ b) :
    let E := exp (b-s)
    let L := mirrorLoss b s
    (∫ z in Ioo (0:ℝ) 1, P (mirrorOrbit b s z) (mirrorStep b s z)) =
      r b * P E E + ∫ y in mirrorBand b s,
        P (L y) (E-L y) + (P (E-L y) (L y) - P E E) := by
  intro E L
  let A := (Ioo 0 (r b)).indicator (fun _ => P E E)
  let f := fun y => P (L y) (E-L y)
  let g := fun y => P (E-L y) (L y) - P E E
  let F := (mirrorBand b s).indicator f
  let G := (mirrorBand b s).indicator g
  have hsub := mirrorBand_subset hs b
  have ha : Ioo 0 (r b) ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo le_rfl
    (exp_le_one_iff.mpr (neg_nonpos.mpr (hs.trans hsb)))
  have ia : IntegrableOn A (Ioo 0 1) :=
    (integrableOn_const (by simp)).indicator measurableSet_Ioo
  have hf : IntegrableOn f (mirrorBand b s) := integrable_loss_test P hp b s
  have hg : IntegrableOn g (mirrorBand b s) :=
    (integrable_loss_test (fun x y => P y x)
      (hp.comp (continuous_snd.prodMk continuous_fst)) b s).sub
        (integrableOn_const (by unfold mirrorBand; simp))
  have iF : Integrable F := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have iG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have ig : Integrable (fun z : ℝ => G (1-z)) :=
    (volume.measurePreserving_sub_left 1).integrable_comp_of_integrable iG
  have he : (∫ z in Ioo (0:ℝ) 1, P (mirrorOrbit b s z) (mirrorStep b s z)) =
      ∫ z in Ioo (0:ℝ) 1, A z + F z + G (1-z) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo,Measure.ae_ne _ (r b),
      Measure.ae_ne _ (1 - r b)] with z hz hn hn'
    exact paired_decomposition P hP hsb hz hn (by intro h; apply hn'; linarith)
  have heG : (∫ z in Ioo (0:ℝ) 1, G (1-z)) = ∫ y in Ioo (0:ℝ) 1, G y := by
    rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left G,sub_self,sub_zero]
  have iAF : IntegrableOn (fun z => A z + F z) (Ioo 0 1) := ia.add iF.integrableOn
  rw [he,integral_add iAF ig.integrableOn,
    integral_add ia iF.integrableOn,heG]
  have hM : MeasurableSet (mirrorBand b s) := measurableSet_Ioo
  unfold A F G
  rw [setIntegral_indicator measurableSet_Ioo,setIntegral_indicator hM,
    setIntegral_indicator hM,inter_eq_self_of_subset_right ha,
    inter_eq_self_of_subset_right hsub,setIntegral_const,Real.volume_real_Ioo,
    sub_zero,max_eq_left (show 0 ≤ r b from (exp_pos _).le),smul_eq_mul,
    add_assoc]
  rw [← integral_add hf hg]

end ParticleReview
