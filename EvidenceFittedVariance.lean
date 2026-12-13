module

public import EvidenceResponseVariance
public import CenteredClassDrift

/-! # Stability of the scalar C1 conditional variance target -/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- For `0 < a ≤ 1`, the prior mean conditional on the strict cut of mass `a` (C1 (55)). -/
def massCutMean (M : Model d) (a : ℝ) (f : Point d → ℝ) : ℝ :=
  (∫ x, cutTest M a f x ∂M.prior) / a

theorem massCutMean_r (M : Model d) (s : ℝ) : massCutMean M (r s) = fluidLiveMean M s := rfl

@[simp] theorem massCutMean_one (M : Model d) (f : Point d → ℝ) :
    massCutMean M 1 f = ∫ x, f x ∂M.prior := by
  simp [massCutMean, cutTest, M.mass_lt_one]

theorem abs_massCutMean_le (M : Model d) {a B : ℝ} (ha : a ∈ Ioc 0 1)
    {f : Point d → ℝ} (hf : ∀ x, |f x| ≤ B) : |massCutMean M a f| ≤ B := by
  rw [massCutMean, abs_div, abs_of_pos ha.1, div_le_iff₀ ha.1]
  change |∫ x, {x | M.mass x < a}.indicator f x ∂M.prior| ≤ _
  rw [integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
  exact (norm_setIntegral_le_of_norm_le_const (f := f) (C := B) (measure_lt_top _ _)
    (fun x _ => hf x)).trans_eq (by rw [prior_mass_cut M ⟨ha.1.le, ha.2⟩])

private theorem abs_cut_integral_change (M : Model d) (a b : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |(∫ x, cutTest M a f x ∂M.prior) - ∫ x, cutTest M b f x ∂M.prior| ≤ B * |a-b| := by
  apply (abs_prior_cutTest_sub_le_strip M a b hf hb).trans
  have hm : M.prior.real (M.mass ⁻¹' Ico (min a b) (max a b)) ≤ |a-b| := by
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    simp [Real.volume_real_Ico, max_sub_min_eq_abs']
  have h := norm_setIntegral_le_of_norm_le_const (μ := M.prior)
    (s := M.mass ⁻¹' Ico (min a b) (max a b)) (f := fun x => |f x|) (C := B)
    (measure_lt_top _ _) (fun x _ => by simpa using hb x)
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hm ((abs_nonneg _).trans (hb 0))))

private theorem abs_cut_integral_response (M : Model d) (a : ℝ) {f g : Point d → ℝ}
    (hf : Integrable f M.prior) (hg : Integrable g M.prior) :
    |(∫ x, cutTest M a f x ∂M.prior) - ∫ x, cutTest M a g x ∂M.prior| ≤
      ∫ x, |f x - g x| ∂M.prior := by
  let S := {x | M.mass x < a}
  have hs : MeasurableSet S := measurableSet_lt M.measurable_mass measurable_const
  change |(∫ x, S.indicator f x ∂_) - ∫ x, S.indicator g x ∂_| ≤ _
  rw [integral_indicator hs, integral_indicator hs, ← integral_sub hf.integrableOn hg.integrableOn]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  exact setIntegral_le_integral (hf.sub hg).abs (ae_of_all _ fun _ => abs_nonneg _)

/-- C1 (57–60) for one bounded test with simultaneous change of mass and
response. Normalizing the estimate by the true mass only requires the fitted
mass to be positive. -/
theorem massCutMean_sub_bound (M : Model d) {a b B : ℝ} (ha : a ∈ Ioc 0 1)
    (hb : b ∈ Ioc 0 1) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    |massCutMean M a f - massCutMean M b g| ≤
      ((∫ x, |f x-g x| ∂M.prior) + 2 * B * |a-b|) / b := by
  have hfi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have hgi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ bg)
  have he : (massCutMean M a f - massCutMean M b g) * b =
      ((∫ x, cutTest M a f x ∂M.prior) - ∫ x, cutTest M b f x ∂M.prior) +
      ((∫ x, cutTest M b f x ∂M.prior) - ∫ x, cutTest M b g x ∂M.prior) +
      (b-a) * massCutMean M a f := by
    unfold massCutMean
    field_simp [ha.1.ne', hb.1.ne']
    ring
  have hmul (v : ℝ) : |v*b| = |v| * b := by rw [abs_mul, abs_of_pos hb.1]
  rw [le_div_iff₀ hb.1, ← hmul, he]
  apply (abs_add_le ..).trans
  have ht := (abs_add_le ..).trans (add_le_add (abs_cut_integral_change M a b hf bf)
    (abs_cut_integral_response M b hfi hgi))
  rw [abs_mul, abs_sub_comm b a]
  linarith only [ht, mul_le_mul_of_nonneg_left (abs_massCutMean_le M ha bf) (abs_nonneg (a-b))]

private theorem abs_square_sub {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |x*x-y*y| ≤ (2*B) * |x-y| := by
  rw [show x*x-y*y = (x+y)*(x-y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (by linarith)) (abs_nonneg _)

/-- The scalar covariance estimate in C1 (60–61), before integration in
birth time. Setting both masses to one gives the original prior term. -/
theorem massCutVariance_sub_bound (M : Model d) {a b B : ℝ} (ha : a ∈ Ioc 0 1)
    (hb : b ∈ Ioc 0 1) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ B) :
    |testCov (massCutMean M a) f f - testCov (massCutMean M b) g g| ≤
      (4*B*(∫ x, |f x-g x| ∂M.prior) + 6*B^2*|a-b|) / b := by
  have B0 := (abs_nonneg _).trans (bf 0)
  have sqb {h : Point d → ℝ} (bh : ∀ x, |h x| ≤ B) (x : Point d) :
      |h x*h x| ≤ B*B := by rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) (bh x)
  have h1 := massCutMean_sub_bound M ha hb hf hg bf bg
  have h2 := massCutMean_sub_bound M ha hb (hf.mul hf) (hg.mul hg) (sqb bf) (sqb bg)
  have h3 := abs_square_sub (abs_massCutMean_le M ha bf) (abs_massCutMean_le M hb bg)
  have hfi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have hgi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B (ae_of_all _ bg)
  have hsq : (∫ x, |f x*f x-g x*g x| ∂M.prior) ≤ (2*B)*(∫ x, |f x-g x| ∂M.prior) := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) ((hfi.sub hgi).abs.const_mul _)
      (ae_of_all _ fun x => abs_square_sub (bf x) (bg x))
  unfold testCov
  rw [sub_sub_sub_comm]
  apply (abs_sub ..).trans
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*B))
  apply (add_le_add h2 h4).trans
  rw [← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hb.1]
  dsimp
  linarith only [hsq]


theorem measurable_massCutMean {A : Type*} [MeasurableSpace A] (M : Model d) {a : A → ℝ} (ha : Measurable a)
    {F : A → Point d → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun s => massCutMean M (a s) (F s)) := by
  let S := {p : A × Point d | M.mass p.2 < a p.1}
  have hS : MeasurableSet S := measurableSet_lt (M.measurable_mass.comp measurable_snd)
    (ha.comp measurable_fst)
  exact ((hF.indicator hS).stronglyMeasurable.integral_prod_right'.measurable).div ha

private theorem integrableOn_massCutVariance (M : Model d) {H B : ℝ}
    {a : ℝ → ℝ} (hma : Measurable a) (ha : ∀ s ∈ Ioo 0 H, a s ∈ Ioc 0 1)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    (bf : ∀ s ∈ Ioo 0 H, ∀ x, |F s x| ≤ B) :
    IntegrableOn (fun s => testCov (massCutMean M (a s)) (F s) (F s)) (Ioo 0 H) := by
  have hm := measurable_massCutMean M hma hF
  have h2 := measurable_massCutMean M hma (F := fun s x => F s x * F s x) (hF.mul hF)
  apply IntegrableOn.of_bound (by simp [Real.volume_Ioo]) (h2.sub (hm.mul hm)).aestronglyMeasurable
    (B*B+B*B)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h := abs_massCutMean_le M (ha s hs) (bf s hs)
  apply (abs_sub ..).trans (add_le_add (abs_massCutMean_le M (ha s hs) (B := B*B) ?_) ?_)
  · intro x
    rw [abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) (bf s hs x)
  · simp only [Pi.mul_apply, abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) h

/-- C1 (56) with fitted mass curve `a` and conditional mean response `F`.
Only the innovation contribution uses the fitted constrained prior. -/
def fittedEvidenceVarianceTarget (M : Model d) (H : ℝ) (a : ℝ → ℝ)
    (F : ℝ → Point d → ℝ) : ℝ :=
  testCov (fun h => ∫ x, h x ∂M.prior) (F 0) (F 0) +
    ∫ s in Ioo 0 H, testCov (massCutMean M (a s)) (F s) (F s)

/-- Scalar C1 (61). A uniform prior-L¹ response error and a uniform
calibration mass error suffice on the full deterministic horizon. The
comparison uses the evidence diagonal for the physical completed statistic. -/
theorem fittedEvidenceVarianceTarget_sub_bound {m l : ℕ} (M : Model d) (tests : Tests M m l)
    {H B ε δ : ℝ} (hH : 0 ≤ H) (hB : 1+H ≤ B) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    {a : ℝ → ℝ} (hma : Measurable a)
    (ha : ∀ s ∈ Ioo 0 H, a s ∈ Ioc 0 1) (hgap : ∀ s ∈ Ioo 0 H, |a s - r s| ≤ δ)
    {F : ℝ → Point d → ℝ} (hF : Measurable (Function.uncurry F))
    (bf : ∀ s ∈ Icc 0 H, ∀ x, |F s x| ≤ B)
    (herr : ∀ s ∈ Icc 0 H, (∫ x, |F s x - evidenceResponse M s H x| ∂M.prior) ≤ ε) :
    |fittedEvidenceVarianceTarget M H a F - limitCov M tests H .evidence H .evidence| ≤
      4*B*ε + H*((4*B*ε + 6*B^2*δ)/r H) := by
  have b0 : 0 ≤ B := by linarith
  let G (s : ℝ) := evidenceResponse M s H
  have hmG (s : ℝ) (hs : s ∈ Icc 0 H) : Measurable (G s) :=
    (boundedBorel_evidenceResponse (A := Unit) M (s := fun _ => s) measurable_const
      (fun _ => hs.1) (fun _ => hs.2)).meas.comp (measurable_const (a := () ) |>.prodMk measurable_id)
  have bg (s : ℝ) (hs : s ∈ Icc 0 H) (x : Point d) : |G s x| ≤ B := by
    have hr : r s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
    have hL : |r s * M.likelihood x| ≤ 1 := by
      rw [abs_of_pos (mul_pos (show 0 < r s from Real.exp_pos _) (M.likelihood_pos x))]
      exact (mul_le_mul_of_nonneg_right hr (M.likelihood_pos x).le).trans (by simpa using M.likelihood_le_one x)
    have h := abs_sub_le (G s x) (r s * M.likelihood x) 0
    simp only [sub_zero] at h
    exact h.trans ((add_le_add (abs_evidenceResponse_sub_le_sharp M hs.1 hs.2 x) hL).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hs.2), hs.1]))
  have hmF (s : ℝ) : Measurable (F s) := hF.comp (measurable_const.prodMk measurable_id)
  have z : 0 ∈ Icc 0 H := ⟨le_rfl,hH⟩
  have hinit := massCutVariance_sub_bound M (a := 1) (b := 1) (by simp) (by simp)
    (hmF 0) (hmG 0 z) (bf 0 z) (bg 0 z)
  have he : massCutMean M 1 = fun h => ∫ x, h x ∂M.prior := funext (massCutMean_one M)
  simp only [he, sub_self, abs_zero, mul_zero, add_zero, div_one] at hinit
  have ihat := integrableOn_massCutVariance M hma ha hF (fun s hs => bf s (Ioo_subset_Icc_self hs))
  have itrue : IntegrableOn (fun s => testCov (fluidLiveMean M s) (G s) (G s)) (Ioo 0 H) := by
    simpa [G] using integrableOn_evidenceResponse_birthCov M hH hH
  rw [limitCov_evidence_eq_response M tests hH hH, min_self, fittedEvidenceVarianceTarget,
    add_sub_add_comm, ← integral_sub ihat itrue]
  apply (abs_add_le ..).trans (add_le_add (hinit.trans (mul_le_mul_of_nonneg_left (herr 0 z)
    (by positivity))) ?_)
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 H) :
      |testCov (massCutMean M (a s)) (F s) (F s) - testCov (fluidLiveMean M s) (G s) (G s)| ≤
        (4*B*ε + 6*B^2*δ)/r H := by
    have hs' := Ioo_subset_Icc_self hs
    have hr : r s ∈ Ioc 0 1 := ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
    apply (massCutVariance_sub_bound M (ha s hs) hr (hmF s) (hmG s hs')
      (bf s hs') (bg s hs')).trans
    apply (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (herr s hs') (by positivity))
      (mul_le_mul_of_nonneg_left (hgap s hs) (by positivity))) hr.1.le).trans
    exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (Real.exp_le_exp.mpr (neg_le_neg hs.2.le))
  exact (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 H)
    (f := fun s => testCov (massCutMean M (a s)) (F s) (F s) - testCov (fluidLiveMean M s) (G s) (G s))
    (by simp [Real.volume_Ioo]) (fun s hs => hpoint s hs)).trans_eq (by simp [Real.volume_real_Ioo, max_eq_left hH, mul_comm])

end NestedSampling
