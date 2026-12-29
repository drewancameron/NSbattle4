module

public import ParticleGrowingBirth

/-! # Innovations of the individual children of a frozen batch

The pre-seed bracket of G2T.19 is unchanged at every child tick, even
given every earlier block of the same batch. Thus the bound on each
unscaled increment is 2B for every width. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M) (k : Width n)

def innovation (j : ℕ) (i : Slot k) (f : Point d → ℝ) (ω : Noise M k) :=
  f (birth S k ω (j+1) i) - prediction S k (live S k ω j) (ω.2 j).1 f

def birthPredictableCov (j : ℕ) (f g : Point d → ℝ) (ω : Noise M k) :=
  let P := prediction S k (live S k ω j) (ω.2 j).1
  P (f*g) - P f * P g

theorem abs_innovation_le (j : ℕ) (i : Slot k) {f : Point d → ℝ} {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) (ω : Noise M k) : |innovation S k j i f ω| ≤ 2 * B :=
  (abs_sub ..).trans ((add_le_add (hb _) (abs_prediction_le S k _ _ hb)).trans_eq (two_mul B).symm)

theorem measurable_prediction_history (j : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[historyFiltration M k j]
      (fun ω => prediction S k (live S k ω j) (ω.2 j).1 f) :=
  @measurable_prediction d n M S k (Noise M k) (historyFiltration M k j) _ _
    (measurable_live_history S k j) (comap_measurable (history M k j)).snd.snd _ hf

theorem measurable_birthPredictableCov_history (j : ℕ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable[historyFiltration M k j] (birthPredictableCov S k j f g) :=
  (measurable_prediction_history S k j (hf.mul hg)).sub
    ((measurable_prediction_history S k j hf).mul (measurable_prediction_history S k j hg))

theorem measurable_innovation_succ (j : ℕ) (i : Slot k) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable[childFiltration M k (childIndex k j i + 1)] (innovation S k j i f) := by
  have hle : historyFiltration M k j ≤ childFiltration M k (childIndex k j i + 1) := by
    refine le_trans ?_ ((childFiltration M k).mono (Nat.le_succ _))
    rw [childFiltration_index]
    exact history_le_childSigma M k j i
  have hX := (measurable_live_history S k j).mono hle le_rfl
  have ho : Measurable[historyFiltration M k j] (fun ω : Noise M k => (ω.2 j).1) :=
    (comap_measurable (history M k j)).snd.snd
  have hY := @measurable_draw_comp d n M S k (Noise M k) (childFiltration M k (childIndex k j i + 1))
    _ _ _ hX (ho.mono hle le_rfl) (measurable_block_succ M k j i)
  exact (hf.comp hY).sub ((measurable_prediction_history S k j hf).mono hle le_rfl)

theorem measurable_innovation (j : ℕ) (i : Slot k) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (innovation S k j i f) :=
  (measurable_innovation_succ S k j i hf).mono ((childFiltration M k).le _) le_rfl

theorem integrable_innovation (j : ℕ) (i : Slot k) {f : Point d → ℝ} (hf : BB f) :
    Integrable (innovation S k j i f) (runLaw M k) :=
  .of_bound (measurable_innovation S k j i hf.meas).aestronglyMeasurable _
    (ae_of_all _ (abs_innovation_le S k j i hf.bound.choose_spec))

private def centeredTest (j : ℕ) (i : Slot k) (f : Point d → ℝ)
    (p : ChildHistory M k j i × Point d) :=
  f p.2 - prediction S k (historyLive S k j p.1.1) p.1.1.2.2 f

private theorem centeredTest_bb (j : ℕ) (i : Slot k) {f : Point d → ℝ} (hf : BB f) :
    BB (centeredTest S k j i f) := by
  refine (hf.comp measurable_snd).sub ?_
  exact ⟨measurable_prediction S k ((measurable_historyLive S k j).comp measurable_fst.fst)
    measurable_fst.fst.snd.snd hf.meas,_,fun _ => abs_prediction_le S k _ _ hf.bound.choose_spec⟩

private theorem centeredTest_eq (j : ℕ) (i : Slot k) (f : Point d → ℝ)
    (ω : Noise M k) (y : Point d) :
    centeredTest S k j i f (childHistory M k j i ω,y) =
      f y - prediction S k (live S k ω j) (ω.2 j).1 f := by
  simp only [centeredTest, childHistory, historyLive_eq]
  rfl

theorem condExp_innovation (j : ℕ) (i : Slot k) {f : Point d → ℝ} (hf : BB f) :
    (runLaw M k)[innovation S k j i f | childFiltration M k (childIndex k j i)]
      =ᵐ[runLaw M k] 0 := by
  have h := condExp_child_history S k j i (centeredTest_bb S k j i hf)
  simp only [centeredTest_eq S k j i] at h
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  let P := childLaw S k (live S k ω j) (ω.2 j).1
  have hi : Integrable f P :=
    .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)
  change (∫ x, f x - (∫ y, f y ∂P) ∂P) = 0
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private theorem centered_product {Y : Type*} [MeasurableSpace Y]
    (P : Measure Y) [IsProbabilityMeasure P] {f g : Y → ℝ} (hf : BB f) (hg : BB g) :
    (∫ y, (f y - ∫ z, f z ∂P) * (g y - ∫ z, g z ∂P) ∂P) =
      (∫ y, (f*g) y ∂P) - (∫ y, f y ∂P) * ∫ y, g y ∂P := by
  have hi {h : Y → ℝ} (hh : BB h) : Integrable h P :=
    .of_bound hh.meas.aestronglyMeasurable _ (ae_of_all _ hh.bound.choose_spec)
  have hsub : Integrable (fun y => g y - ∫ z, g z ∂P) P := (hi hg).sub (integrable_const _)
  have hfg : Integrable (fun y => f y * g y - f y * (∫ z, g z ∂P)) P :=
    (hi (hf.mul hg)).sub ((hi hf).mul_const _)
  simp_rw [sub_mul, mul_sub (f _) (g _)]
  rw [integral_sub hfg (hsub.const_mul _),
    integral_sub (hi (hf.mul hg)) ((hi hf).mul_const _), integral_const_mul,
    integral_sub (hi hg) (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self, mul_zero, sub_zero, integral_mul_const]
  rfl

theorem condExp_innovation_cov (j : ℕ) (i : Slot k) {f g : Point d → ℝ}
    (hf : BB f) (hg : BB g) :
    (runLaw M k)[innovation S k j i f * innovation S k j i g |
      childFiltration M k (childIndex k j i)] =ᵐ[runLaw M k] birthPredictableCov S k j f g := by
  have h := condExp_child_history S k j i
    ((centeredTest_bb S k j i hf).mul (centeredTest_bb S k j i hg))
  simp only [centeredTest_eq S k j i] at h
  exact h.trans (Filter.Eventually.of_forall fun ω =>
    centered_product (childLaw S k (live S k ω j) (ω.2 j).1) hf hg)

end ParticleReview.Growing
