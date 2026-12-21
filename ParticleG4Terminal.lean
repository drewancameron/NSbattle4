module

public import ParticleG4Weighted
public import ParticleG4Incidence
public import ParticleG4Pairs
import MovingCutTimeModulus

/-! # G4. Terminal transfer for both slots at the common observation time

Compare one slot at a time with the cut applied to the history that starts
at the reset. The single-slot estimate is uniform in the reset index.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem terminal_slot (hrev : S.Reversible) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n b (s : ℝ), s ∈ Icc 0 H → b ≤ completed n s →
      ∀ (f : Point d → ℝ), Measurable f → (∀ x, |f x| ≤ B) →
      ∀ W : Label n → Noise M.toSamplerData n → ℝ, (∀ a, Measurable (W a)) →
      (∀ a ω, |W a ω| ≤ B * resetRecordCount S n b (completed n H) a ω) →
      let X := fun ω => (∑ a, W a ω * (resetLive S n b (completed n s) a ω f -
        resetRecord S n b (completed n s) a ω (cutTest M (r s) f))) / population n
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  obtain ⟨R,hR,hr⟩ := reset_weighted_rate S hrev hH hB
  refine ⟨R,hR,?_⟩
  intro n b s hs hbs f hf bf W hW bW X
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf bf (r s)
  have hN : 0 < population n := by unfold population; positivity
  have hk : completed n s ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hm : Measurable X := (Finset.measurable_fun_sum _ fun a _ =>
    (hW a).mul ((measurable_resetLive S n b _ a hf).sub
      (measurable_resetRecord_full S n b _ a hg))).div_const _
  apply hr n b s hs X hm
  intro ω
  refine ⟨fun a => W a ω,fun a => resetLive S n b (completed n s) a ω f -
    resetRecord S n b (completed n s) a ω (cutTest M (r s) f),rfl,fun a => bW a ω,?_,?_⟩
  · intro a
    have hd := resetRecordCount_mono S n b a ω hk
    have h1 := (resetLive_bound S n b (completed n s) a ω bf).trans (mul_le_mul_of_nonneg_left
      ((resetLiveCount_le_record S n b _ a ω).trans hd) hB)
    have h2 := (resetRecord_bound S n b (completed n s) a ω bg).trans
      (mul_le_mul_of_nonneg_left hd hB)
    have h3 := (abs_nonneg _).trans h2
    exact (abs_sub ..).trans ((add_le_add h1 h2).trans (by linarith))
  · exact (resetLive_record_cut_bound S n b (completed n s) hbs ω (r s) bf).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hB)

variable (hrev : S.Reversible) {l t : ℝ} {f g : Point d → ℝ} {C D : ℝ}
    (ht : 0 ≤ t) (hlt : l ≤ t) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
include hrev ht hlt hf hg bf bg

theorem resetTerminal_rate :
    ∃ R : ℝ, ∀ n,
      let X := fun ω => resetGram S n ω l t f g -
        (∑ a, resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) f) *
          resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) g)) / population n
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, |X ω| ∂runLaw M.toSamplerData n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
  let H := t
  let B := max C D
  have hB : 0 ≤ B := ((abs_nonneg _).trans (bf 0)).trans (le_max_left ..)
  have hH : 0 ≤ H := ht
  have bf' x : |f x| ≤ B := (bf x).trans (le_max_left ..)
  have bg' x : |g x| ≤ B := (bg x).trans (le_max_right ..)
  obtain ⟨hF,bF⟩ := movingCut_test_bound M hf bf' (r t)
  obtain ⟨R,_,hr⟩ := terminal_slot S hrev hH hB
  refine ⟨2*R,?_⟩
  intro n X
  have hN : 0 < population n := by unfold population; positivity
  let μ := runLaw M.toSamplerData n
  let L (a : Label n) (ω : Noise M.toSamplerData n) := resetLive S n (completed n l) (completed n t) a ω g
  let P (a : Label n) (ω : Noise M.toSamplerData n) :=
    resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) f)
  let Y ω := (∑ a, L a ω * (resetLive S n (completed n l) (completed n t) a ω f - P a ω)) / population n
  let Z ω := (∑ a, P a ω * (L a ω -
    resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) g))) / population n
  have hmL (a) : Measurable (L a) := measurable_resetLive S n (completed n l) _ a hg
  have hmP (a) : Measurable (P a) :=
    measurable_resetRecord_full S n (completed n l) _ a hF
  have hL (a ω) : |L a ω| ≤ B * resetRecordCount S n (completed n l) (completed n H) a ω :=
    (resetLive_bound S n _ _ a ω bg').trans
      (mul_le_mul_of_nonneg_left (resetLiveCount_le_record S n _ _ a ω) hB)
  have hP (a ω) : |P a ω| ≤ B * resetRecordCount S n (completed n l) (completed n H) a ω :=
    resetRecord_bound S n _ _ a ω bF
  have hk : completed n l ≤ completed n t := Nat.floor_mono (mul_le_mul_of_nonneg_left hlt hN.le)
  obtain ⟨hiY,hY⟩ := hr n _ t ⟨ht,le_rfl⟩ hk f hf bf' L hmL hL
  obtain ⟨hiZ,hZ⟩ := hr n _ t ⟨ht,le_rfl⟩ hk g hg bg' P hmP hP
  have he : X = fun ω => Y ω + Z ω := by
    funext ω
    unfold X resetGram Y Z L P
    rw [← sub_div,← add_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact congrArg (· / population n) (Finset.sum_congr rfl fun a _ => by ring)
  rw [he]
  have hYZ : Integrable (fun ω => Y ω + Z ω) μ := hiY.add hiZ
  refine ⟨hYZ,(integral_mono hYZ.abs (hiY.abs.add hiZ.abs) (fun _ => abs_add_le ..)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hiY.abs hiZ.abs]
  exact (add_le_add hY hZ).trans_eq (by ring)

theorem resetTerminal_integrable (n : ℕ) :
    Integrable (fun ω => resetGram S n ω l t f g -
      (∑ a, resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) f) *
        resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) g)) / population n)
          (runLaw M.toSamplerData n) := by
  obtain ⟨_,hr⟩ := resetTerminal_rate S hrev ht hlt hf hg bf bg
  exact (hr n).1

theorem resetTerminal_limit :
    Tendsto (fun n => ∫ ω, |resetGram S n ω l t f g -
      (∑ a, resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) f) *
        resetRecord S n (completed n l) (completed n t) a ω (cutTest M (r t) g)) / population n|
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  obtain ⟨R,hr⟩ := resetTerminal_rate S hrev ht hlt hf hg bf bg
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hr n).2)
    ((Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hpop)).const_div_atTop R)

end ParticleReview
