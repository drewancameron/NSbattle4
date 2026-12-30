module

public import ParticleIntrinsicWeighted
public import ParticleIntrinsicEventual
public import ParticleIntrinsicFloor
public import ParticleIntrinsicProduct

/-! # Actual moments of the original ratio at deadlines of logarithmic order

An upper deadline controls the reciprocal denominator via the initial
sample. A lower deadline beyond the crossing controls the miss probability.
The two bounds serve different purposes. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Menu.Lift.Stopped
open Intrinsic
variable {d : ℕ} {E : Type*} [MeasurableSpace E] [MeasurableEq E]
    {ι : Type} [MeasurableSpace ι] {M : Model d} {π : Measure E} [IsProbabilityMeasure π]
    {z L u : E → ℝ} {K : ι → Fin M.T → Kernel E E}
    {D : Lift M π z K} [D.Joint] [D.Stable] [D.Controlled]
    {i : ℝ → ι} {Q : Selector E ι → Prop} {δ t B U : ℝ}

/-- A uniform score makes the inverse initial mean controllable on all
sufficiently large rows. No tracking condition enters the fourth moment. -/
theorem raw_fourth (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π) (hlaw : π.map L = unitDraw)
    (C : Selector E ι) (hu : Measurable u) (bu : ∀ y, |L y * u y| ≤ U)
    (H : ℕ → ℝ) (hH : ∃ b > t, ∀ᶠ n in atTop, b ≤ H n)
    (upper : ∃ j : ℕ, 0 < j ∧ ∀ᶠ n in atTop, H n ≤ (j:ℝ) * Real.log (population n)) :
    let c := (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)
    let F := fun n ζ => |Real.sqrt (population n) *
      (D.targetPosterior C L u n ζ (D.deadlineIndex C L δ (H n) n ζ) - c)| ^ 4
    ∃ A : ℝ, ∀ᶠ n in atTop, Integrable (F n) (targetLaw M π n) ∧
      (∫ ζ, F n ζ ∂targetLaw M π n) ≤ A := by
  intro c F
  obtain ⟨j,hj,he⟩ := upper
  let g := fun y => L y * (u y - c) / 1
  have hg : Measurable g := (hL.mul (hu.sub_const _)).div_const _
  have bg (y : E) : |g y| ≤ U + B * |c| := by
    simp only [g,div_one,mul_sub]
    refine (abs_sub _ _).trans (add_le_add (bu y) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb y) (abs_nonneg _)
  have hzero : (∫ y, g y ∂π) = 0 := by
    have hi : Integrable L π := .of_bound hL.aestronglyMeasurable B (ae_of_all _ hb)
    have hw : Integrable (fun y => L y * u y) π :=
      .of_bound (hL.mul hu).aestronglyMeasurable U (ae_of_all _ bu)
    simp only [g,div_one,mul_sub]
    rw [integral_sub hw (hi.mul_const _),integral_mul_const]
    unfold c
    rw [mul_div_cancel₀ _ hm.ne',sub_self]
  obtain ⟨A,hA⟩ := (h.scaled_totals hL h0 hb hδ C hg bg 16 (by decide)).2 H hH
  obtain ⟨A',hA'⟩ := (h.scaled_totals hL h0 hb hδ C hL hb (32*j) (by omega)).2 H hH
  obtain ⟨R,hR,hprod⟩ := inverse_product hm j
  simp only [hzero, sub_zero] at hA
  refine ⟨R * (1 + A + A' + Real.exp 16), ?_⟩
  filter_upwards [he,eventually_ge_atTop 16] with n hn hn'
  have hn16 : 16 ≤ population n := by
    have hp : (16:ℝ) ≤ n := by exact_mod_cast hn'
    unfold population
    linarith
  obtain ⟨hfloor,hi,bi⟩ := D.deadline_floor C hL h0 hlaw δ j n hn16 hn
  let J := D.deadlineIndex C L δ (H n) n
  let X := fun ζ => Real.sqrt (population n) * D.targetTotal C n ζ (J ζ) g
  let Z := fun ζ => D.targetTotal C n ζ (J ζ) L
  let I := fun ζ : TargetNoise M E n => (∑ l, L (ζ.1 l)) / population n
  let G := (fun _ : TargetNoise M E n => (1:ℝ)) + (fun ζ => |X ζ| ^ 16) +
    (fun ζ => |Real.sqrt (population n) * (Z ζ - ∫ y, L y ∂π)| ^ (32*j)) +
    (fun ζ => ((I ζ)⁻¹)^8)
  have hG : Integrable G (targetLaw M π n) :=
    (((integrable_const _).add (hA n).1).add (hA' n).1).add hi
  have hle : ∀ᵐ ζ ∂targetLaw M π n, F n ζ ≤ R * G ζ := by
    filter_upwards [hfloor] with ζ hζ
    have hpos : 0 < population n ^ j * Z ζ := hζ.1.trans_le hζ.2
    have hp : 0 < Z ζ := pos_of_mul_pos_right hpos (by unfold population; positivity)
    have hx := hprod n (X ζ) (Z ζ) (I ζ) hζ.1 hζ.2
    have hrat := D.targetPosterior_sub C L u c one_ne_zero (n := n) (ζ := ζ) (k := J ζ) hp.ne'
    rw [one_mul] at hrat
    change |Real.sqrt (population n) * (D.targetPosterior C L u n ζ (J ζ) - c)| ^ 4 ≤ _
    rw [hrat,← mul_assoc]
    exact hx
  have hF : Measurable (F n) := by
    have hw := D.measurable_targetPosterior_index C hL hu (D.measurable_deadlineIndex C hL δ (H n) n)
    exact (continuous_abs.measurable.comp ((hw.sub_const c).const_mul _)).pow_const 4
  have hiF : Integrable (F n) (targetLaw M π n) := by
    apply (hG.const_mul R).mono' hF.aestronglyMeasurable
    filter_upwards [hle] with ζ hζ
    rw [Real.norm_of_nonneg (show 0 ≤ F n ζ by unfold F; positivity)]
    exact hζ
  refine ⟨hiF,(integral_mono_ae hiF (hG.const_mul R) hle).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hR
  unfold G X Z J I
  rw [integral_add' (((integrable_const _).add (hA n).1).add (hA' n).1) hi,
    integral_add' ((integrable_const _).add (hA n).1) (hA' n).1,
    integral_add' (integrable_const _) (hA n).1,integral_const,probReal_univ,one_smul]
  exact add_le_add (add_le_add (add_le_add le_rfl (hA n).2) (hA' n).2) bi

/-- A single variance for the uncapped search, all admissible finite
searches, and actual raw moments when the deadlines are at most logarithmic. -/
theorem weighted_uniform (h : D.Stopped L i δ t Q) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y)
    (hb : ∀ y, |L y| ≤ B) (hδ : 0 < δ) (hm : 0 < ∫ y, L y ∂π) (hlaw : π.map L = unitDraw)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |L y * u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun (J : ∀ n, TargetNoise M E n → ℕ) n ζ => D.targetPosterior C L u n ζ (J n ζ)
      let c := (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)
      Weighted (targetLaw M π) (Y (D.targetIndex C L δ)) c V ∧
      ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
        let J := fun n => D.deadlineIndex C L δ (H n) n
        Weighted (targetLaw M π) (Y J) c V ∧
        ((∃ j : ℕ, 0 < j ∧ ∀ᶠ n in atTop, H n ≤ (j:ℝ) * Real.log (population n)) →
          Mix.Report (targetLaw M π) (Y J) c V) := by
  obtain ⟨V,hV,both⟩ := h.weighted hL h0 hb hδ hm hu bu
  obtain ⟨_,bu⟩ := bu
  refine ⟨V,hV,fun C hC => ?_⟩
  obtain ⟨uncapped,deadlines⟩ := both C hC
  refine ⟨uncapped,fun H hH => ⟨deadlines H hH,fun upper => ?_⟩⟩
  exact eventual_report hV (fun n => D.measurable_targetPosterior_index C hL hu
    (D.measurable_deadlineIndex C hL δ (H n) n)) (deadlines H hH).1
    (h.raw_fourth hL h0 hb hδ hm hlaw C hu bu H hH upper)

end ParticleReview.Menu.Lift.Stopped
