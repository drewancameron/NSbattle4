module

public import EvidenceFittedQuantiles
public import EvidenceCutOperator
public import EvidenceCentre

/-! # C1 (28), (44), (47). Simulating one fitted replacement

The fitting sample is fixed in each noise integral. The Borel results also
allow the fitting sample, cut, seed and noise to vary together.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
open Classical in
/-- C1 (28), including the weak comparison with the acceptance uniform. -/
def fittedAttempt (M : Model d) (X : Fin m → Point d) (a : ℝ)
    (x : Point d) (w : Point d × ℝ) : Point d :=
  let y := x + w.1
  if fittedCut M X a y ∧ w.2 ≤ min 1 (M.p y / M.p x) then y else x

theorem measurable_fittedAttempt (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    {x : Ω → Point d} {w : Ω → Point d × ℝ}
    (hX : Measurable X) (ha : Measurable a) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => fittedAttempt M (X ω) (a ω) (x ω) (w ω)) := by
  have hy := hx.add hw.fst
  have hp := M.p_smooth.continuous.measurable
  exact Measurable.ite ((measurableSet_fittedCut M hX ha hy).inter (measurableSet_le hw.snd
    (measurable_const.min ((hp.comp hy).div (hp.comp hx))))) hy hx

theorem integral_fittedAttempt (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ w, f (fittedAttempt M X a x w) ∂M.proposal.prod unitDraw) =
      attemptTest M (fittedMass M X a) f x := by
  classical
  rw [integral_prod (fun w => f (fittedAttempt M X a x w)) (Integrable.of_bound (hf.comp (measurable_fittedAttempt M
    measurable_const measurable_const measurable_const measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun _ => hb _)), ← fittedAttemptTest_eq]
  unfold fittedAttemptTest
  apply integral_congr_ae
  filter_upwards with e
  by_cases h : fittedCut M X a (x+e)
  · let b := min 1 (M.p (x+e) / M.p x)
    have hb0 : 0 ≤ b := le_min zero_le_one (div_nonneg (M.p_pos _).le (M.p_pos _).le)
    have hm : unitDraw.real (Iic b) = b := by
      rw [unitDraw, restrict_Ioo_eq_restrict_Ioc, measureReal_restrict_apply measurableSet_Iic,
        Iic_inter_Ioc_of_le (show b ≤ 1 from min_le_left ..), Real.volume_real_Ioc,
        sub_zero, max_eq_left hb0]
    have hc : unitDraw.real (Iic b)ᶜ = 1 - b := by
      have he := measureReal_add_measureReal_compl (μ := unitDraw) (measurableSet_Iic (a := b))
      rw [hm, probReal_univ] at he
      linarith
    have heq : (fun u => f (fittedAttempt M X a x (e,u))) =
        (Iic b).piecewise (fun _ => f (x+e)) (fun _ => f x) := by
      funext u
      simp [fittedAttempt, h, Set.piecewise, b, apply_ite f]
    rw [heq, integral_piecewise measurableSet_Iic integrableOn_const integrableOn_const]
    simp only [setIntegral_const, hm, hc, smul_eq_mul, ite_eq_left h]
    rfl
  · simp [fittedAttempt, h]

abbrev fittedWalkLaw (M : Model d) (k : ℕ) :=
  Measure.pi (fun _ : Fin k => M.proposal.prod unitDraw)

def fittedWalk (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d)
    {k : ℕ} (w : Fin k → Point d × ℝ) : Point d :=
  (List.finRange k).foldl (fun z i => fittedAttempt M X a z (w i)) x

theorem measurable_fittedWalk (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    {x : Ω → Point d} {k : ℕ} {w : Ω → Fin k → Point d × ℝ}
    (hX : Measurable X) (ha : Measurable a) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => fittedWalk M (X ω) (a ω) (x ω) (w ω)) := by
  unfold fittedWalk
  induction List.finRange k generalizing x with
  | nil => exact hx
  | cons j js ih => exact ih (measurable_fittedAttempt M hX ha hx hw.eval)

theorem integral_fittedWalk (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d)
    (k : ℕ) {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ w, f (fittedWalk M X a x w) ∂fittedWalkLaw M k) =
      ((attemptTest M (fittedMass M X a))^[k] f) x := by
  let Q := M.proposal.prod unitDraw
  induction k generalizing x with
  | zero => simp [fittedWalk]
  | succ k ih =>
    let u := fun p : (Point d × ℝ) × (Fin k → Point d × ℝ) =>
      f (fittedWalk M X a (fittedAttempt M X a x p.1) p.2)
    have hu : Measurable u := hf.comp (measurable_fittedWalk M measurable_const measurable_const
      (measurable_fittedAttempt M measurable_const measurable_const measurable_const measurable_fst)
      measurable_snd)
    have huInt : Integrable u (Q.prod (fittedWalkLaw M k)) :=
      .of_bound hu.aestronglyMeasurable C (ae_of_all _ fun _ => hb _)
    have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => Q) 0).integral_comp' u
    have hfirst : (∫ w, f (fittedWalk M X a x w) ∂fittedWalkLaw M (k+1)) =
        ∫ p, u p ∂Q.prod (fittedWalkLaw M k) := by
      simpa only [fittedWalk, List.finRange_succ, List.foldl_cons, List.foldl_map, u,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Equiv.coe_fn_symm_mk,
        Fin.removeNth, Fin.succAbove_zero] using hsplit
    rw [hfirst, integral_prod _ huInt, Function.iterate_succ_apply',
      ← integral_fittedAttempt M X a x (measurable_iterate_attemptTest M _ k hf)
        (abs_iterate_attemptTest_le M _ k hb)]
    exact integral_congr_ae (ae_of_all _ fun e => ih (fittedAttempt M X a x e))

theorem integral_fittedReplacement (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ w, f (fittedWalk M X a x w) ∂fittedWalkLaw M M.T) =
      fittedReplacementTest M X a f x := by
  rw [fittedReplacementTest_eq]
  exact integral_fittedWalk M X a x M.T hf hb

open Classical in
/-- One jump in (44). A failed strict cut contributes zero without evaluating
the continuation. -/
def fittedJump (M : Model d) (X : Fin m → Point d) (a : ℝ) (f : Point d → ℝ)
    (x : Point d) (w : Fin M.T → Point d × ℝ) : ℝ :=
  if fittedCut M X a x then f (fittedWalk M X a x w) else 0

theorem measurable_fittedJump (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    {x : Ω → Point d} {w : Ω → Fin M.T → Point d × ℝ} {f : Ω → Point d → ℝ}
    (hX : Measurable X) (ha : Measurable a) (hx : Measurable x) (hw : Measurable w)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun ω => fittedJump M (X ω) (a ω) (f ω) (x ω) (w ω)) :=
  Measurable.ite (measurableSet_fittedCut M hX ha hx)
    (hf.comp (measurable_id.prodMk (measurable_fittedWalk M hX ha hx hw))) measurable_const

theorem integral_fittedJump (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    (∫ w, fittedJump M X a f x w ∂fittedWalkLaw M M.T) =
      cutTest M (fittedMass M X a) (replacementTest M (fittedMass M X a) f) x := by
  by_cases h : fittedCut M X a x
  · simp only [fittedJump, ite_eq_left h, cutTest, ite_eq_left ((fittedCut_iff ..).mp h),
      integral_fittedReplacement M X a x hf hb, fittedReplacementTest_eq]
  · have hn := mt (fittedCut_iff M X a x).mpr h
    simp [fittedJump, cutTest, h, hn]

open Classical in
/-- Unweighted last increment in (47) from a surviving path endpoint.
The forcing cut applies to that endpoint before all T new attempts. -/
def fittedForcingDraw (M : Model d) (X : Fin m → Point d) (a : ℝ)
    (x : Point d) (w : Fin M.T → Point d × ℝ) : ℝ :=
  if fittedCut M X a x then M.likelihood (fittedWalk M X a x w) - M.likelihood x else 0

theorem measurable_fittedForcingDraw (M : Model d) {X : Ω → Fin m → Point d} {a : Ω → ℝ}
    {x : Ω → Point d} {w : Ω → Fin M.T → Point d × ℝ}
    (hX : Measurable X) (ha : Measurable a) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun ω => fittedForcingDraw M (X ω) (a ω) (x ω) (w ω)) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact Measurable.ite (measurableSet_fittedCut M hX ha hx)
    ((hL.comp (measurable_fittedWalk M hX ha hx hw)).sub (hL.comp hx)) measurable_const

theorem abs_fittedForcingDraw_le (M : Model d) (X : Fin m → Point d) (a : ℝ)
    (x : Point d) (w : Fin M.T → Point d × ℝ) :
    |fittedForcingDraw M X a x w| ≤ 1 := by
  unfold fittedForcingDraw
  split
  · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (M.likelihood_pos _).le).trans (M.likelihood_le_one _),
      (sub_le_self _ (M.likelihood_pos _).le).trans (M.likelihood_le_one _)⟩
  · simp

theorem integral_fittedForcingDraw (M : Model d) (X : Fin m → Point d) (a : ℝ) (x : Point d) :
    (∫ w, fittedForcingDraw M X a x w ∂fittedWalkLaw M M.T) =
      evidenceForcingAtMass M (fittedMass M X a) x := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hb (y) : |M.likelihood y| ≤ 1 :=
    (abs_of_pos (M.likelihood_pos y)).trans_le (M.likelihood_le_one y)
  by_cases h : fittedCut M X a x
  · have hi : Integrable (fun w => M.likelihood (fittedWalk M X a x w)) (fittedWalkLaw M M.T) :=
      .of_bound (hL.comp (measurable_fittedWalk M measurable_const measurable_const
        measurable_const measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun _ => hb _)
    simp only [fittedForcingDraw, ite_eq_left h, evidenceForcingAtMass, cutTest,
      ite_eq_left ((fittedCut_iff ..).mp h)]
    rw [integral_sub hi (integrable_const _), integral_fittedReplacement M X a x hL hb,
      fittedReplacementTest_eq, integral_const, probReal_univ, one_smul]
  · have hn := mt (fittedCut_iff M X a x).mpr h
    simp [fittedForcingDraw, evidenceForcingAtMass, cutTest, h, hn]

end NestedSampling
