module

public import ParticleFamilyWeighted
public import ParticleFamilyGram
import MovingCutTimeModulus

/-! # G1, terminal transfer from historical cuts to live family products

Use one time's live sum and the other time's historical cut as weights in
successive comparisons. The bounds use the common cumulative sizes at the
later time. No independence between the two times is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem terminal_slot (hrev : S.Reversible) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n (s : ℝ), s ∈ Icc 0 H →
      ∀ (f : Point d → ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      ∀ W : Label n → Noise M.toSamplerData n → ℝ, (∀ a, Measurable (W a)) →
      (∀ a ω, |W a ω| ≤ B * familyRecordCount S n (completed n H) a ω) →
      let X := fun ω => (∑ a, W a ω * (familyLive S n (completed n s) a ω f -
        familyRecord S n (completed n s) a ω (cutTest M (r s) f))) / population n
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  obtain ⟨R,hR,hr⟩ := family_weighted_rate S hrev hH hB
  refine ⟨R,hR,?_⟩
  intro n s hs f hf bf W hW bW X
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf bf (r s)
  have hN : 0 < population n := by unfold population; positivity
  have hk : completed n s ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hm : Measurable X := (Finset.measurable_fun_sum _ fun a _ =>
    (hW a).mul ((measurable_familyLive S n _ a hf).sub
      ((measurable_familyRecord S n _ a hg).mono
        ((completedFiltration M.toSamplerData n).le _) le_rfl))).div_const _
  apply hr n s hs X hm
  intro ω
  refine ⟨fun a => W a ω,fun a => familyLive S n (completed n s) a ω f -
    familyRecord S n (completed n s) a ω (cutTest M (r s) f),rfl,fun a => bW a ω,?_,?_⟩
  · intro a
    have hd := familyRecordCount_mono S n a ω hk
    have h1 := (familyLive_bound S n (completed n s) a ω bf).trans (mul_le_mul_of_nonneg_left
      ((familyLiveCount_le_record S n _ a ω).trans hd) hB)
    have h2 := (familyRecord_bound S n (completed n s) a ω bg).trans
      (mul_le_mul_of_nonneg_left hd hB)
    have h3 := (abs_nonneg _).trans h2
    exact (abs_sub ..).trans ((add_le_add h1 h2).trans (by linarith))
  · exact (familyLive_record_cut_bound S n (completed n s) ω (r s) bf).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB)

variable (hrev : S.Reversible) {t u : ℝ} {f g : Point d → ℝ} {C D : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
include hrev ht hu hf hg bf bg

theorem familyTerminal_rate :
    ∃ R : ℝ, ∀ n,
      let X := fun ω => markedGram S n ω t f u g -
        (∑ a, familyRecord S n (completed n t) a ω (cutTest M (r t) f) *
          familyRecord S n (completed n u) a ω (cutTest M (r u) g)) / population n
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  let H := max t u
  let B := max C D
  have hB : 0 ≤ B := ((abs_nonneg _).trans (bf 0)).trans (le_max_left ..)
  have hH : 0 ≤ H := ht.trans (le_max_left ..)
  have bf' x : |f x| ≤ B := (bf x).trans (le_max_left ..)
  have bg' x : |g x| ≤ B := (bg x).trans (le_max_right ..)
  obtain ⟨hF,bF⟩ := movingCut_test_bound M hf bf' (r t)
  obtain ⟨R,_,hr⟩ := terminal_slot S hrev hH hB
  refine ⟨2*R,?_⟩
  intro n X
  have hN : 0 < population n := by unfold population; positivity
  let μ := runLaw M.toSamplerData n
  let L (a : Label n) (ω : Noise M.toSamplerData n) := familyLive S n (completed n u) a ω g
  let P (a : Label n) (ω : Noise M.toSamplerData n) :=
    familyRecord S n (completed n t) a ω (cutTest M (r t) f)
  let Y ω := (∑ a, L a ω * (familyLive S n (completed n t) a ω f - P a ω)) / population n
  let Z ω := (∑ a, P a ω * (L a ω -
    familyRecord S n (completed n u) a ω (cutTest M (r u) g))) / population n
  have hmL (a) : Measurable (L a) := measurable_familyLive S n _ a hg
  have hmP (a) : Measurable (P a) :=
    (measurable_familyRecord S n _ a hF).mono ((completedFiltration M.toSamplerData n).le _) le_rfl
  have hL (a ω) : |L a ω| ≤ B * familyRecordCount S n (completed n H) a ω :=
    (familyLive_bound S n _ a ω bg').trans (mul_le_mul_of_nonneg_left
      ((familyLiveCount_le_record S n _ a ω).trans (familyRecordCount_mono S n a ω
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (le_max_right t u) hN.le)))) hB)
  have hP (a ω) : |P a ω| ≤ B * familyRecordCount S n (completed n H) a ω :=
    (familyRecord_bound S n _ a ω bF).trans (mul_le_mul_of_nonneg_left
      (familyRecordCount_mono S n a ω (Nat.floor_mono
        (mul_le_mul_of_nonneg_left (le_max_left t u) hN.le))) hB)
  obtain ⟨hiY,hY⟩ := hr n t ⟨ht,le_max_left ..⟩ f hf bf' L hmL hL
  obtain ⟨hiZ,hZ⟩ := hr n u ⟨hu,le_max_right ..⟩ g hg bg' P hmP hP
  have he : X = fun ω => Y ω + Z ω := by
    funext ω
    unfold X markedGram Y Z L P
    rw [← sub_div,← add_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact congrArg (· / population n) (Finset.sum_congr rfl fun a _ => by ring)
  rw [he]
  have hYZ : Integrable (fun ω => Y ω + Z ω) μ := hiY.add hiZ
  refine ⟨hYZ,(integral_mono hYZ.abs (hiY.abs.add hiZ.abs) (fun _ => abs_add_le ..)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hiY.abs hiZ.abs]
  exact (add_le_add hY hZ).trans_eq (by ring)

theorem familyTerminal_integrable (n : ℕ) :
    Integrable (fun ω => markedGram S n ω t f u g -
      (∑ a, familyRecord S n (completed n t) a ω (cutTest M (r t) f) *
        familyRecord S n (completed n u) a ω (cutTest M (r u) g)) / population n)
          (runLaw M.toSamplerData n) := by
  obtain ⟨_,hr⟩ := familyTerminal_rate S hrev ht hu hf hg bf bg
  exact (hr n).1

theorem familyTerminal_limit :
    Tendsto (fun n => ∫ ω, |markedGram S n ω t f u g -
      (∑ a, familyRecord S n (completed n t) a ω (cutTest M (r t) f) *
        familyRecord S n (completed n u) a ω (cutTest M (r u) g)) / population n|
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨R,hr⟩ := familyTerminal_rate S hrev ht hu hf hg bf bg
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hr n).2)
    ((Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hpop)).const_div_atTop R)

end ParticleReview
